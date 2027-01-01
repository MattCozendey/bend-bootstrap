# The save of a lane that gives its offer back, as a move of the state
# ====================================================================
#
# What ./lanes_quits_done.bend says of the save, and the state before the pass, make Moves of ./lanes_room_rest.bend: the lane writes the records of its offer and of its entries, the four links of ./lanes_quits_zones.bend and no cell.

import Base
import ./lanes_say.bend as Sy
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Link/proofs/frames.bend as Fm
import ./lanes_rest_quiet.bend as Qu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_apart.bend as Ap
import ./lanes_main.bend as M
import ./lanes_goes.bend as Go
import ./lanes_ground.bend as E
import ./lanes_ground_memory.bend as Mg
import ./lanes_halt_same.bend as Hs
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln
import ./lanes_noted_left.bend as Nl
import ./lanes_all_lists.bend as Ls2
import ./lanes_lost.bend as Lo
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_real.bend as Rr
import ./lanes_saved.bend as Sa
import ./lanes_saves_writes.bend as Sw
import ./lanes_turn_keeps.bend as Tk
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_apart.bend as Qa
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_zones.bend as Qz
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest_told.bend as Td
import ./lanes_rest_word.bend as Wo

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

# The buffers of the save
# -----------------------

def view(+l: Nat, +two: Nat, +ys: List<&2, U32>, +v: Mm.Buffers, +ds: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +w: Mm.Buffers, t: Tk.Turn(L.Save.code(), Gr.U(l), ys, v, ds, us, y, w, Ln.Start(l, two), Sl.Slice.size(two))) -> S.View.of(w, l, two, y):
  Tk.seen.view(y, ds, w, Ln.Start(l, two), Sl.Slice.size(two), 0, Tk.seen(L.Save.code(), Gr.U(l), ys, v, ds, us, y, w, Ln.Start(l, two), Sl.Slice.size(two), 0, t))

# the last word that the lane says of its offer, on the state
def said(+l: Nat, +two: Nat, +y: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +x: U32, h: S.View.of(w, l, two, y), n: S.Note.is(y, id, i, x)) -> S.Note.is(w, id, i, x):
  %Tk.read.one(y, w, U32.add(Ls.At(id), i), Tk.same.one(y, w, Tk.shared.at(y, w, Ln.Start(l, two), Sl.Slice.size(two), h))) : {_ == Some{x} : Maybe<&2, U32>}
  n

def holds(+v: Mm.Buffers, +u: Mm.Buffers, +e: Nat, +q: {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, h: Ro2.Holds(v, e)) -> Ro2.Holds(u, e):
  match h:
    case Tuple{+n, Tuple{a, b}}:
      (n, ((%q : {_ == Some{n} : Maybe<&2, U32>}; a), b))

def size.view(+l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: S.View.of(u, l, two, v)) -> {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}:
  Hs.size.same(u, v, 1, Tk.same.one(v, u, Tk.shared.at(v, u, Ln.Start(l, two), Sl.Slice.size(two), h)))

def small(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> Gc.Le(U32.to_nat(U32.mul(U32.from_nat(q), 16384)), 1073741824n):
  %Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Nl.T14(q)), Nl.size(q, h)) : Gc.Le(U32.to_nat(_), 1073741824n)
  +a = {Gr.U(Nl.T14(q)) : U32}
  K.le.trans(U32.to_nat(a), 1n+U32.to_nat(a), 1073741824n, K.le.right(1n, U32.to_nat(a)), K.lt.le(U32.to_nat(a), U32.to_nat(1073741824), Q.lt.nat(a, 1073741824, Fm.lt.pow30(Nl.T14(q), Nl.f30(q, h)))))

def fits(+u: Mm.Buffers, h: Hp.Ex(Nat, q => Nl.Sized(u, q))) -> Re.Memory.fits(u):
  match h:
    case Tuple{+q, Tuple{+e, +lt}}:
      (U32.mul(U32.from_nat(q), 16384), (e, small(q, lt)))

# The result that the lane has still to write at the other half
# ------------------------------------------------------------

def half(+b: U32, h: Qn.Bank(b)) -> Gc.Alt({U32.add(2, b) == 2 : U32}, {U32.add(2, b) == 3 : U32}):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : Gc.Alt({U32.add(2, _) == 2 : U32}, {U32.add(2, _) == 3 : U32})
      Inl{{==}}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : Gc.Alt({U32.add(2, _) == 2 : U32}, {U32.add(2, _) == 3 : U32})
      Inr{{==}}

def waits(+js: List<&2, U32>, +v: Mm.Buffers, +y: Mm.Buffers, +w: Mm.Buffers, +l: Nat, +two: Nat, +e: U32, +id: Nat, +es: Es(), +b: U32, +vy: S.View.of(w, l, two, y), +hl: Gc.Le(1n+l, 64n), ep: N.Lane.link(w, two, l, G.At.epoch(), e), h: Sw.Left(js, v, y, two, id, es, b)) -> N.Echo.waits(w, two, e, 0n, id, U32.add(2, b), 3):
  match h:
    case Tuple{Tuple{Tuple{a, Tuple{c, _}}, _}, _}:
      (l, (K.le.of_zero(l), (hl, (ep, ((y, (vy, a)), (y, (vy, c)))))))

def still(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +owns: List<&2, Nat>, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +hb: Qn.Bank(b), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +vw: S.View.of(u, l, N.Prog.two(g), vu), +ep: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), e),
  +k: Sa.Keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w), +vy: S.View.of(w, l, N.Prog.two(g), y), +lf: Sw.Left(Sw.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b)) -> N.Fresh.one(N.Turn{g, q, s, r, e, wd}, 1n+l, owns, w, id):
  +two = N.Prog.two(g)
  Inr{Inr{(U32.add(2, b), (3, (half(b, hb), waits(Sw.Calm(two), v, y, w, l, two, e, id, es, b, vy, hl,
    Wo.lane.view(l, two, G.At.epoch(), e, u, w, Td.small(two, ro), {==}, Wo.read.if(True{}, g, l, Qr.Recs(id, es, b, w), Qz.Links(), Nil{}, cs, u, w, l, G.At.epoch(), K.eq.refl(l), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), Qz.fine(), ro, hl, k), (vu, (vw, ep))), lf))))}}

# The parts of the move
# ---------------------

def back(l: Nat, +g: N.Prog, +rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, h: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many())) -> Re.Back.fine(l, g, rs, Nil{}, cs, u):
  match l:
    case 0n:
      Inl{{==}}
    case 1n+(+j):
      Inr{Inr{h}}

def miss() -> Re.Links.miss(Qz.Links()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

def ends.low(+g: N.Prog, +j: Nat, +rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +ro: Re.Room(N.Prog.two(g)), +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))), k: Sa.Keeps(Re.Zones(g, 1n+j, cs, rs, Qz.Links(), Nil{}), u, w)) -> {Me.Read(w, 0, Gr.U(p)) == Me.Read(u, 0, Gr.U(p)) : Maybe<&2, U32>}:
  Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Qu.word(g, 1n+j, rs, Qz.Links(), Nil{}, cs, u, w, p, Qz.fine(), ro, {==}, hp, k))

def ends(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ks: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, Qz.Links(), Nil{}), u, w), +t: Qs.Thin(l, N.Prog.two(g), ks, u, w)) -> E.Ends.up(u, w):
  match l k t:
    case 0n _ +t:
      Hs.end.up(u, w, Lo.fst(Hs.End.same(u, w), {Me.Read(w, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Maybe<&2, U32>}, Qh.fixed(N.Prog.two(g), ks, u, w, t)))
    case 1n+(+j) +k _:
      Hs.end.up(u, w, (ends.low(g, j, rs, cs, u, w, 28n, ro, {==}, k), ends.low(g, j, rs, cs, u, w, 29n, ro, {==}, k)))

# The move
# --------

# the records of a lane that works, as ./lanes_quits_recs.bend asks for them. +k: the numbers are there once
def Has(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), M.Whole(u, 1)), Gc.And(Gc.And(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), N.Noted(S.Entries.ids(es), N.Cells.notes(cs))),
    Gc.And(Gc.And(Ls2.Once(Ls2.On(S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss))), {S.Nats.has(S.Said.ids(ss), id) == False{} : Bool}), Gc.And(N.Records.quiet(S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss), u), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many())))))

def recs(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +b: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hb: Qn.Bank(b), +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +mn: S.Note.is(w, id, U32.add(2, J.Other(b)), 3), +t: N.Turn, +fo: N.Fresh.one(t, 1n+l, S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, es, ys)), w, id), h: Has(g, l, zs, id, o, fs, p, es, ys, ss, cs, u), +ap: Qa.Apart(S.Entries.ids(es), S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys)))) ->
  Gc.And(Re.Recs.now(Qr.Recs(id, es, b, w), cs, u, w), Gc.And(Al.Recs.right(Qr.Recs(id, es, b, w), l, S.All{Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}, u, t, w), Gc.And(Re.Back.fine(l, g, Qr.Recs(id, es, b, w), Nil{}, cs, u), Re.Memory.fits(u)))):
  match h:
    case Tuple{Tuple{+re, +wh}, Tuple{Tuple{+a, +n}, Tuple{Tuple{+k, +no}, Tuple{+rq, +mo}}}}:
      (Qr.now(N.Prog.layout(g), cs, u, w, id, es, b, sz, re, wh, hb, a, n, mn), (Qr.rights(zs, id, o, fs, l, p, es, ys, ss, ck, b, w, u, hb, k, no, rq, t, fo, ap), (back(l, g, Qr.Recs(id, es, b, w), cs, u, mo), fits(u, Nl.pages(u, wh)))))

def Fine(+g: N.Prog, +l: Nat, +a: S.All, +cs: S.Cells, +rs: Re.Recs(), +u: Mm.Buffers, +w: Mm.Buffers, +t: N.Turn) -> Data:
  Gc.And(Re.Recs.now(rs, cs, u, w), Gc.And(Al.Recs.right(rs, l, a, u, t, w), Gc.And(Re.Back.fine(l, g, rs, Nil{}, cs, u), Re.Memory.fits(u))))

def last(+js: List<&2, U32>, +v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +b: U32, h: Sw.Left(js, v, y, two, id, es, b)) -> S.Note.is(y, id, U32.add(2, J.Other(b)), 3):
  match h:
    case Tuple{_, Tuple{_, mn}}:
      mn

def half.of(+b: U32, h: Qn.Bank(b)) -> Gc.Alt({U32.add(2, b) == 2 : U32}, {U32.add(2, b) == 3 : U32}):
  match h:
    case Inl{a}:
      Inl{(%Equal.sym(U32, b, 0, a) : {U32.add(2, _) == 2 : U32}; {==})}
    case Inr{a}:
      Inr{(%Equal.sym(U32, b, 1, a) : {U32.add(2, _) == 3 : U32}; {==})}

def back.word(+js: List<&2, U32>, +v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +b: U32, h: Sw.Left(js, v, y, two, id, es, b)) -> S.Link.is(y, two, G.At.echo(), Sy.Back(id, b)):
  match h:
    case Tuple{Tuple{Tuple{a, _}, _}, _}:
      a

# LEMMA: the lane had nothing to say, and it owes now a half of the record that it worked for
def owes(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +b: U32, +vu: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers,
  hb: Qn.Bank(b), vw: S.View.of(u, l, N.Prog.two(g), vu), ec: S.Link.is(vu, N.Prog.two(g), G.At.echo(), 0), vy: S.View.of(w, l, N.Prog.two(g), y), lf: Sw.Left(Sw.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b)) -> Re.Echo.right(g, l, Qz.Links(), S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys)), u, w):
  Inr{((vu, (vw, ec)), Inr{(id, (U32.add(2, b), (half.of(b, hb), (Qr.own.it(zs, id, o, fs, l, p, Nil{}, ys), (y, (vy, back.word(Sw.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b, lf)))))))})}

def join(+g: N.Prog, +l: Nat, +a: S.All, +cs: S.Cells, +rs: Re.Recs(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers,
  of: Ap.Of(N.Cells.lanes(cs), l, s), en: Ro2.Ends(l, s, e), pg: Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), ho: Ro2.Holds(vu, e), +vw: S.View.of(u, l, N.Prog.two(g), vu), ov: Re.Echo.right(g, l, Qz.Links(), S.Tasks.owns(N.All.tasks(a)), u, w), k: Sa.Keeps(Re.Zones(g, l, cs, rs, Qz.Links(), Nil{}), u, w), +t: N.Turn, f: Fine(g, l, a, cs, rs, u, w, t)) ->
  Rr2.Moves(g, l, rs, Qz.Links(), a, cs, s, e, nx, u, w, t):
  match f:
    case Tuple{rn, Tuple{rr, Tuple{bf, mf}}}:
      ((of, (en, (pg, holds(vu, u, e, size.view(l, N.Prog.two(g), vu, u, vw), ho)))), ((k, (Qz.fine(), miss())), (rn, (rr, (ov, (bf, mf))))))

# LEMMA. mv: the room of the lane (Room.law of ./lanes_room.bend)
def moves(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +b: U32, +s: S.Space, +e: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers,
  +hb: Qn.Bank(b), +of: Ap.Of(N.Cells.lanes(cs), l, s), +en: Ro2.Ends(l, s, e), +pg: Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), +ho: Ro2.Holds(vu, e), +vw: S.View.of(u, l, N.Prog.two(g), vu), +ec: S.Link.is(vu, N.Prog.two(g), G.At.echo(), 0),
  +k: Sa.Keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w), +vy: S.View.of(w, l, N.Prog.two(g), y), +lf: Sw.Left(Sw.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b), +h: Has(g, l, zs, id, o, fs, p, es, ys, ss, cs, u), +t: N.Turn, +fo: N.Fresh.one(t, 1n+l, S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, es, ys)), w, id), +ap: Qa.Apart(S.Entries.ids(es), S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys)))) -> Rr2.Moves(g, l, Qr.Recs(id, es, b, w), Qz.Links(), S.All{Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}, cs, s, e, nx, u, w, t):
  +two = N.Prog.two(g)
  +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
  +sz = {Rr.size.keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w, 1, k, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
  +mn = said(l, two, y, w, id, U32.add(2, J.Other(b)), 3, vy, last(Sw.Calm(two), v, y, two, id, es, b, lf))
  join(g, l, S.All{Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}, cs, rs, s, e, nx, vu, u, w, of, en, pg, ho, vw, owes(g, l, zs, id, o, fs, p, es, ys, b, vu, u, w, v, y, hb, vw, ec, vy, lf), k, t, recs(g, l, zs, id, o, fs, p, es, ys, ss, ck, cs, b, u, w, hb, sz, mn, t, fo, h, ap))
