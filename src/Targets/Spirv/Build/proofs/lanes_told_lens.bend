# The state over a write of full or short
# ======================================
#
# As ./lanes_inside_lens.bend, and the lane wrote one link more, which ./lanes_told_slice.bend names.
#
#   Wrote        what the lane wrote: that link is 1 now
#   echo, lane   LEMMAS: what the state says of the slice of l

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_fresh_code.bend as Fc
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_echo.bend as Rec
import ./lanes_rest_others.bend as Ro
import ./lanes_echo_half.bend as Eh
import ./lanes_rest_real.bend as Rr
import ./lanes_told_slice.bend as Is
import ./lanes_gives_many.bend as Gm
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_rest_told.bend as Td

def Nats() -> Data:
  List<&2, Nat>

def Mu() -> Data:
  Maybe<&2, U32>

# What the lane wrote
# -------------------

# the words of the link that the lane wrote are none of those that the state names
def fine(li: Bool) -> Gc.And(Re.Links.fine([Is.Li(li)]), Re.Links.boards([Is.Li(li)])):
  match li:
    case True{}:
      ((({==}, {==}), Unit{}), ({==}, Unit{}))
    case False{}:
      ((({==}, {==}), Unit{}), ({==}, Unit{}))

def Wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Gc.And(Sa.Keeps(Is.Zones(g, l, cs, li), u, w), Gc.And(Re.Memory.fits(u), N.Lane.link(w, N.Prog.two(g), l, Is.Li(li), 1))))

def buf(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, h: Wrote(g, l, cs, li, u, w)) -> Ro.Buf(g, l, Nil{}, [Is.Li(li)], Nil{}, cs, cs, u, w):
  ((_, r), (k, _)) = h
  (k, (r, fine(li)))

def size(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, h: Wrote(g, l, cs, li, u, w)) -> {W.Size(w, 0) == W.Size(u, 0) : Mu()}:
  (_, (k, _)) = h
  Rr.size.keeps(Is.Zones(g, l, cs, li), u, w, 0, k, {==})

def view(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +h: Wrote(g, l, cs, li, u, w), e: S.View.of(u, l, N.Prog.two(g), v)) -> Hp.Ex(Mm.Buffers, x => S.View.of(w, l, N.Prog.two(g), x)):
  ((_, +r), _) = h
  Rec.view(N.Prog.two(g), l, v, u, w, r, Equal.sym(Mu(), W.Size(w, 0), W.Size(u, 0), size(g, l, cs, li, u, w, h)), e)

def views(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, h: Wrote(g, l, cs, li, u, w), a: S.View.of(u, l, N.Prog.two(g), v), b: S.View.of(w, l, N.Prog.two(g), x)) -> Is.Views(g, l, cs, li, u, w, v, x):
  (r, (k, _)) = h
  (r, (k, (a, b)))

# the link is 1 in the view
def told.at(li: Bool, +two: Nat, +l: Nat, +w: Mm.Buffers, +x: Mm.Buffers, sm: Sw.Small(two), +vw: S.View.of(w, l, two, x), h: N.Lane.link(w, two, l, Is.Li(li), 1)) -> Is.Told(li, two, x):
  match li h:
    case True{} h:
      Gm.seen(w, two, l, x, 89n, 1, {==}, sm, vw, h)
    case False{} h:
      Gm.seen(w, two, l, x, 87n, 1, {==}, sm, vw, h)

def told(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, h: Wrote(g, l, cs, li, u, w), +vw: S.View.of(w, l, N.Prog.two(g), x)) -> Is.Told(li, N.Prog.two(g), x):
  ((_, ro), (_, (_, t))) = h
  told.at(li, N.Prog.two(g), l, w, x, Td.small(N.Prog.two(g), ro), vw, t)

def told.view(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, h: Is.Views(g, l, cs, li, u, w, v, x)) -> S.View.of(w, l, N.Prog.two(g), x):
  (_, (_, (_, a))) = h
  a

# The slice of a lane
# -------------------

def echo(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +k: Wrote(g, l, cs, li, u, w), +ts: Re.Tasks(), +said: Nats(), +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers,
  +e4: Is.Link.same(two, v, x, G.At.echo()), +e5: Is.Link.same(two, v, x, U32.inc(G.At.echo())), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, two, v, u, N.Cells.notes(cs), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, two, x, w, N.Cells.notes(cs), ts, said):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), S.Link(x, two, G.At.echo()), S.Link(v, two, G.At.echo()), Some{0}, e4, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{b, Tuple{c, Tuple{+n, Tuple{d, z}}}}}}}}}:
      Inr{(id, (i, (y, (Equal.trans(Mu(), S.Link(x, two, G.At.echo()), S.Link(v, two, G.At.echo()), Some{U32.add(S.Bytes(id), U32.shln(i, 2n))}, e4, a), (Equal.trans(Mu(), S.Link(x, two, U32.inc(G.At.echo())), S.Link(v, two, U32.inc(G.At.echo())), Some{y}, e5, b), (Eh.quiet(g, l, [Is.Li(li)], cs, u, w, id, i, y, Ro.buf.keeps(g, l, Nil{}, [Is.Li(li)], Nil{}, cs, cs, u, w, buf(g, l, cs, li, u, w, k)), he, n, c), (n, (d,
        Ro.last(g, l, Nil{}, [Is.Li(li)], Nil{}, cs, cs, u, w, q, s, r, e, wd, o, ho, hw, hr, id, buf(g, l, cs, li, u, w, k), ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

def echo.first(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +e4: Is.Link.same(two, u, w, G.At.echo()), h: N.Echo.first(1n, u, two, r)) -> N.Echo.first(1n, w, two, r):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), S.Link(w, two, G.At.echo()), S.Link(u, two, G.At.echo()), Some{0}, e4, a)}
    case Inr{Tuple{+id, a}}:
      Inr{(id, Equal.trans(Mu(), S.Link(w, two, G.At.echo()), S.Link(u, two, G.At.echo()), Some{U32.add(S.Bytes(id), U32.shln(U32.add(2, Bool.pick(U32, Nat.is_eq(1n, 0n), r, N.Other(r))), 2n))}, e4, a))}

def before(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +e: U32, +h: Is.Views(g, l, cs, li, u, w, v, x), m: N.Made.before(v, N.Prog.two(g), e)) -> N.Made.before(x, N.Prog.two(g), e):
  (+y, (a, b)) = m
  (y, (Is.links(g, l, cs, li, u, w, v, x, G.At.made(), y, {==}, Is.free(li, G.At.made(), {==}, {==}), h, a), b))

def piece(+g: N.Prog, +e: U32, +i: Nat, cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: U32, +k: U32, +c: U32, +b: Bool, +yb: S.Yes(b), +h: Is.Views(g, 1n+i, cs, li, u, w, v, x), +rs: Is.Regs(Is.Named(), v, x), n: N.Piece.now(g, e, i, cs, u, v, p, k, c, b)) -> N.Piece.now(g, e, i, cs, w, x, p, k, c, b):
  match cs h n:
    case S.Cells{+m, +shown, +notes, +ss} +h Inl{Tuple{Tuple{a, le}, Tuple{+s, Tuple{d, Tuple{f, Tuple{Tuple{o, o1}, _}}}}}}:
      Inl{((Is.links(g, 1n+i, S.Cells{m, shown, notes, ss}, li, u, w, v, x, G.At.made(), U32.inc(e), {==}, Is.free(li, G.At.made(), {==}, {==}), h, a), le), (s, (d, (f, ((Is.old(v, x, S.Bytes(N.Space.old(s)), rs, o), o1), Inl{yb})))))}
    case S.Cells{+m, +shown, +notes, +ss} +h Inr{Tuple{a, z}}:
      Inr{(before(g, 1n+i, S.Cells{m, shown, notes, ss}, li, u, w, v, x, e, h, a), z)}

# what the state says of the lane 1+i when it sees v
def Says(+t: N.Turn, +g: N.Prog, +e: U32, +i: Nat, +ts: Re.Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.Alt(Gc.And(Hp.Ex(U32, z => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), z), S.Yes(U32.is_lt(z, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(i, cs, p, n, c))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, 2n+i, ts, said, cs, bs, v, p, n, c, i)))

def lane.at(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +k: Wrote(g, 1n+i, cs, li, u, w), +ts: Re.Tasks(), +said: Nats(), +p: U32, +n: U32, +c: U32, +bu: S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)),
  +v: Mm.Buffers, +x: Mm.Buffers, +vw: Is.Views(g, 1n+i, cs, li, u, w, v, x), +rs: Is.Regs(Is.Named(), v, x), h: Says(N.Turn{g, q, s, r, e, wd}, g, e, i, ts, said, cs, u, v, p, n, c)) -> Says(N.Turn{g, q, s, r, e, wd}, g, e, i, ts, said, cs, w, x, p, n, c):
  match h:
    case Inl{Tuple{Tuple{+z, Tuple{a, b}}, Tuple{m, f}}}:
      Inl{((z, (Is.links(g, 1n+i, cs, li, u, w, v, x, G.At.epoch(), z, {==}, Is.free(li, G.At.epoch(), {==}, {==}), vw, a), b)), (before(g, 1n+i, cs, li, u, w, v, x, e, vw, m), f))}
    case Inr{Tuple{ep, Tuple{fr, Tuple{ec, Tuple{_, pc}}}}}:
      Inr{(Is.links(g, 1n+i, cs, li, u, w, v, x, G.At.epoch(), e, {==}, Is.free(li, G.At.epoch(), {==}, {==}), vw, ep), (Is.full(li, g, 1n+i, cs, u, w, v, x, vw, told(g, 1n+i, cs, li, u, w, x, k, told.view(g, 1n+i, cs, li, u, w, v, x, vw)), fr),
        (echo(g, 1n+i, cs, li, u, w, q, s, r, e, wd, 2n+i, K.le.refl(2n+i), hw, hr, he, k, ts, said, N.Prog.two(g), v, x, Is.link(g, 1n+i, cs, li, u, w, v, x, G.At.echo(), {==}, Is.free(li, G.At.echo(), {==}, {==}), vw), Is.link(g, 1n+i, cs, li, u, w, v, x, U32.inc(G.At.echo()), {==}, Is.free(li, U32.inc(G.At.echo()), {==}, {==}), vw), ec),
          (Inl{bu}, piece(g, e, i, cs, li, u, w, v, x, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), bu, vw, rs, pc)))))}

def lane.with(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +k: Wrote(g, 1n+i, cs, li, u, w), +sd: Is.Steady(1n+i, N.Prog.two(g), u, w), +ts: Re.Tasks(), +said: Nats(), +p: U32, +n: U32, +c: U32, +bu: S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)),
  +v: Mm.Buffers, +vo: S.View.of(u, 1n+i, N.Prog.two(g), v), sr: N.Status.right(v), bl: Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}}), h: Says(N.Turn{g, q, s, r, e, wd}, g, e, i, ts, said, cs, u, v, p, n, c), y: Hp.Ex(Mm.Buffers, x => S.View.of(w, 1n+i, N.Prog.two(g), x))) ->
    Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+i, ts, said, cs, w, p, n, c, i):
  (+x, +y1) = y
  +vw = {views(g, 1n+i, cs, li, u, w, v, x, k, vo, y1) : Is.Views(g, 1n+i, cs, li, u, w, v, x)}
  +rs = {Is.regs(g, i, cs, li, u, w, v, x, vw, sd) : Is.Regs(Is.Named(), v, x)}
  (x, ((y1, (Is.status(g, 1n+i, cs, li, u, w, v, x, vw, sr), Is.blank(N.Prog.nums(g), Nt.Wd.raw{Nil{}}, v, x, rs, bl))), lane.at(g, i, cs, li, u, w, q, s, r, e, wd, hw, hr, he, k, ts, said, p, n, c, bu, v, x, vw, rs, h)))

# LEMMA
def lane(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +k: Wrote(g, 1n+i, cs, li, u, w), +sd: Is.Steady(1n+i, N.Prog.two(g), u, w), +ts: Re.Tasks(), +said: Nats(), +p: U32, +n: U32, +c: U32, +bu: S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)),
  h: Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+i, ts, said, cs, u, p, n, c, i)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+i, ts, said, cs, w, p, n, c, i):
  match h:
    case Tuple{+v, Tuple{Tuple{+vo, Tuple{sr, bl}}, z}}:
      lane.with(g, i, cs, li, u, w, q, s, r, e, wd, hw, hr, he, k, sd, ts, said, p, n, c, bu, v, vo, sr, bl, z, view(g, 1n+i, cs, li, u, w, v, k, vo))
