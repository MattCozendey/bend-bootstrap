# The slice of a lane that gave its work up
# =========================================
#
# LEMMA slot: what the state says of the lane 1 + k itself (Re.Own.lane of ./lanes_rest.bend), when its memory is w of ./lanes_gives_ran.bend: it has no task, its slice says so, and its room is that of a lane without work.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_fewer.bend as Fw
import ./lanes_fresh_code.bend as Fc
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_save.bend as Gv
import ./lanes_gives_slice.bend as Gs
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_now.bend as N
import ./lanes_reads.bend as Lr
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_others.bend as Ro
import ./lanes_echo_half.bend as Eh
import ./lanes_saved.bend as Sa
import ./lanes_rest_records.bend as Rr
import ./lanes_state.bend as S
import ./lanes_turned.bend as T
import ./lanes_turned_state.bend as Ts

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The slice
# ---------

# THE WRITES. v: what the lane saw, and the record is written in v1
def Wrote(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers) -> Data:
  Gc.And(S.View.of(u, l, two, v), Gc.And(S.View.of(ds, l, two, v1), {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Maybe<&2, Mm.Buffers>}))

def one(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +ds: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +va: S.View.of(u, l, two, a), wr: Wrote(two, l, id, b, u, ds, v, v1), h: Gs.One.sim(Sl.Slice.links(two), v1, x, p)) -> Gs.One.sim(Sl.Slice.links(two), a, x, p):
  match wr h:
    case _ Inl{e}:
      Inl{e}
    case Tuple{+vv, Tuple{_, +w}} Inr{e}:
      Inr{Equal.trans(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(v1, 0, Gr.U(p)), Me.Read(a, 0, Gr.U(p)), e, St.word(two, l, id, b, u, a, v, v1, p, lt, va, vv, w))}

def words(n: Nat, +two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +ds: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +x: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +va: S.View.of(u, l, two, a), +wr: Wrote(two, l, id, b, u, ds, v, v1), h: Gs.Words(n, Sl.Slice.links(two), v1, x)) -> Gs.Words(n, Sl.Slice.links(two), a, x):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{c, more}:
      (one(two, l, id, b, u, ds, a, v, v1, x, p, K.le.lt(p, Sl.Slice.size(two), hn), va, wr, c), words(p, two, l, id, b, u, ds, a, v, v1, x, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), va, wr, more))

# a: a view of the slice in u
def sim(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +u: Mm.Buffers, +ds: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +x: Mm.Buffers, +va: S.View.of(u, l, two, a), +wr: Wrote(two, l, id, b, u, ds, v, v1), h: Gs.Sim(two, v1, x)) -> Gs.Sim(two, a, x):
  words(Sl.Slice.size(two), two, l, id, b, u, ds, a, v, v1, x, K.le.refl(Sl.Slice.size(two)), va, wr, h)

# The room
# --------

def shown(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.View.of(u, l, two, v)) -> Sc.Buffer.same(v, u, 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      e

def rests(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +x: Mm.Buffers, +s: S.Space, +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +fi: Gt.First(id, b, bs, ds), +ei: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, +va: S.View.of(u, 1n+k, N.Prog.two(g), a), +h: St.Has(g, cl, u, id, b, t),
  wr: Wrote(N.Prog.two(g), 1n+k, id, b, u, ds, v, v1), +m: Gs.Sim(N.Prog.two(g), v1, x), +sh: Sc.Shared.same(x, v1), r: N.Room.rests(N.Prog.nums(g), cl, a, s)) -> N.Room.rests(N.Prog.nums(g), St.Told(id, b, cl), x, s):
  match wr:
    case Tuple{+vv, Tuple{+vd, +w}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      Gs.rests(N.Prog.nums(g), St.Told(id, b, cl), two, v1, x, s, m, sh, St.room(g, k, id, b, t, cl, u, bs, ds, a, v1, s, ro, tw, fi, ei, shown(l, two, u, a, va), shown(l, two, ds, v1, vd), St.low(64n, two, l, id, b, u, a, v, v1, K.le.trans(64n, 128n, Sl.Slice.size(two), {==}, K.le.add(128n, Sl.Slice.links(two))), va, vv, w), h, r))

# its room is there: the lane had no task, or its room was ready
def Ready(+g: N.Prog, +k: Nat, +cl: S.Cells, +v: Mm.Buffers, +busy: Bool) -> Data:
  Gc.Alt(No(busy), Gs.Room(g, k, cl, v))

def choose(+g: N.Prog, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +x: Mm.Buffers, +s: S.Space, +busy: Bool, +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +fi: Gt.First(id, b, bs, ds), +ei: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, +va: S.View.of(u, 1n+k, N.Prog.two(g), a), +vv: S.View.of(u, 1n+k, N.Prog.two(g), v), +h: St.Has(g, cl, u, id, b, t),
  +wr: Wrote(N.Prog.two(g), 1n+k, id, b, u, ds, v, v1), +m: Gs.Sim(N.Prog.two(g), v1, x), +sh: Sc.Shared.same(x, v1), rd: Ready(g, k, cl, v, busy), r: Gc.Alt(S.Yes(busy), N.Room.rests(N.Prog.nums(g), cl, a, s))) -> N.Room.rests(N.Prog.nums(g), St.Told(id, b, cl), x, s):
  match rd r:
    case _ Inr{r}:
      rests(g, k, id, b, t, cl, u, bs, ds, a, v, v1, x, s, ro, tw, fi, ei, va, h, wr, m, sh, r)
    case Inr{r} Inl{_}:
      rests(g, k, id, b, t, cl, u, bs, ds, v, v, v1, x, s, ro, tw, fi, ei, vv, h, wr, m, sh, Gs.room.of(g, k, cl, v, s, ei, r))
    case Inl{+no} Inl{y}:
      K.ff(N.Room.rests(N.Prog.nums(g), St.Told(id, b, cl), x, s), (%no : {_ == True{} : Bool}; y))

def piece(+g: N.Prog, +e: U32, +k: Nat, +id: Nat, +b: Bool, +t: U32, cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +v1: Mm.Buffers, +x: Mm.Buffers, +p: U32, +n: U32, +c: U32, +busy: Bool, +no: Bool, +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +fi: Gt.First(id, b, bs, ds), +va: S.View.of(u, 1n+k, N.Prog.two(g), a), +vv: S.View.of(u, 1n+k, N.Prog.two(g), v), +h: St.Has(g, cl, u, id, b, t),
  +wr: Wrote(N.Prog.two(g), 1n+k, id, b, u, ds, v, v1), +m: Gs.Sim(N.Prog.two(g), v1, x), +ma: Gs.Sim(N.Prog.two(g), a, x), +sh: Sc.Shared.same(x, v1), +rd: Ready(g, k, cl, v, busy), z: N.Piece.now(g, e, k, cl, u, a, p, n, c, busy)) -> N.Piece.now(g, e, k, St.Told(id, b, cl), w, x, p, n, c, no):
  match cl h rd z:
    case S.Cells{+s1, +s2, +s3, +s4} +h +rd Inl{Tuple{Tuple{+a1, +a2}, Tuple{+s, Tuple{+ei, Tuple{+a4, Tuple{Tuple{+a5, +a6}, +r}}}}}}:
      +two = N.Prog.two(g)
      Inl{((Gs.link(two, a, x, 86n, U32.inc(e), ma, {==}, {==}, a1), a2), (s, (ei, (a4, ((Gs.control(two, a, x, 42n, S.Bytes(N.Space.old(s)), ma, {==}, {==}, a5), a6),
        Inr{choose(g, k, id, b, t, S.Cells{s1, s2, s3, s4}, u, bs, ds, a, v, v1, x, s, busy, ro, tw, fi, ei, va, vv, h, wr, m, sh, rd, r)})))))}
    case S.Cells{+s1, +s2, +s3, +s4} _ _ Inr{Tuple{+a1, +a2}}:
      Inr{(Gs.made(N.Prog.two(g), a, x, e, ma, a1), a2)}

# The lane
# --------

def notes(+id: Nat, +b: Bool, cl: S.Cells) -> {N.Cells.notes(cl) == N.Cells.notes(St.Told(id, b, cl)) : List<&2, Gc.Spot>}:
  match cl:
    case S.Cells{_, _, _, _}:
      {==}

def free(+id: Nat, +b: Bool, +k: Nat, cl: S.Cells, +p: U32, +n: U32, +c: U32, h: N.Piece.free(k, cl, p, n, c)) -> N.Piece.free(k, St.Told(id, b, cl), p, n, c):
  match cl:
    case S.Cells{_, _, _, _}:
      h

def works(b: Bool, +id0: Nat, +owns: Re.Nats()) -> Rr.Works(Gt.Rc(id0, b), owns):
  match b:
    case False{}:
      (Inr{({==}, {==})}, Unit{})
    case True{}:
      (Inr{({==}, {==})}, Unit{})

def half(+g: N.Prog, +l: Nat, +id0: Nat, +b: Bool, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +y: U32, +owns: Re.Nats(), +k: Sa.Keeps(Re.Zones(g, l, cs, Gt.Rc(id0, b), [17], Nil{}), u, w), he: Eh.Held(g, u, cs), +nw: Re.Recs.now(Gt.Rc(id0, b), cs, u, w), +n: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +d: S.Yes(Bool.not(S.Nats.has(owns, id))), h: Gc.And(Eh.Two(i), S.Note.is(u, id, U32.sub(5, i), y))) ->
  Gc.And(Eh.Two(i), S.Note.is(w, id, U32.sub(5, i), y)):
  match he:
    case Tuple{+rl, +fi}:
      Eh.calm(g, l, Gt.Rc(id0, b), [17], cs, u, w, owns, id, i, y, k, rl, fi, nw, works(b, id0, owns), n, d, h)

def held(+g: N.Prog, +cl: S.Cells, +u: Mm.Buffers, +id: Nat, +b: Bool, +t: U32, h: St.Has(g, cl, u, id, b, t)) -> Eh.Held(g, u, cl):
  match h:
    case Tuple{Tuple{f, a}, _}:
      (a, f)

def echo(+g: N.Prog, +l: Nat, +id0: Nat, +b: Bool, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +nw: Re.Recs.now(Gt.Rc(id0, b), cs, u, w), +kp: Ro.Buf(g, l, Gt.Rc(id0, b), [17], Nil{}, cs, cs2, u, w), +ts: Re.Tasks(), +said: Re.Nats(), +v: Mm.Buffers, +x: Mm.Buffers, +m: Gs.Sim(N.Prog.two(g), v, x),
  h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), v, u, N.Cells.notes(cs), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, N.Cells.notes(cs), ts, said):
  match h:
    case Inl{a}:
      Inl{Gs.link(N.Prog.two(g), v, x, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{a0, Tuple{c, Tuple{+n, Tuple{+d, z}}}}}}}}}:
      Inr{(id, (i, (y, (Gs.link(N.Prog.two(g), v, x, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a), (Gs.link(N.Prog.two(g), v, x, 105n, y, m, {==}, {==}, a0), (half(g, l, id0, b, cs, u, w, id, i, y, S.Tasks.owns(ts), Ro.buf.keeps(g, l, Gt.Rc(id0, b), [17], Nil{}, cs, cs2, u, w, kp), he, nw, n, d, c), (n, (d,
        Ro.last(g, l, Gt.Rc(id0, b), [17], Nil{}, cs, cs2, u, w, q, s, r, e, wd, o, ho, hw, hr, id, kp, ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

# what the other parts give
def Given(+g: N.Prog, +r: U32, +wd: Nat, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(wd, 64n), S.Yes(U32.is_lt(r, 2))), Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Sv.Twin(u, bs), Gc.And(Gc.And(Gt.First(id, b, bs, ds), St.Rest(ds, w)), Gc.And(St.Has(g, cl, u, id, b, t), Ro.Buf(g, 1n+k, Gt.Rc(id, b), [17], Nil{}, cl, St.Told(id, b, cl), u, w))))))

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +v1: Mm.Buffers, +a: Mm.Buffers, +x: Mm.Buffers, se: Given(g, r, wd, k, id, b, t, cl, u, bs, ds, w), +va: S.View.of(u, 1n+k, N.Prog.two(g), a), +vv: S.View.of(u, 1n+k, N.Prog.two(g), v), +wr: Wrote(N.Prog.two(g), 1n+k, id, b, u, ds, v, v1), +m: Gs.Sim(N.Prog.two(g), v1, x), +ma: Gs.Sim(N.Prog.two(g), a, x), +sh: Sc.Shared.same(x, v1),
  +ze: Gc.And(S.Link.is(x, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(x, N.Prog.two(g), 44, 0), S.Link.is(x, N.Prog.two(g), 45, 0))), +rd: Ready(g, k, cl, v, S.Nats.has(S.Tasks.lanes(ts), 1n+k)),
  h: Gc.Alt(Gc.And(Hp.Ex(U32, y => Gc.And(S.Link.is(a, N.Prog.two(g), G.At.epoch(), y), S.Yes(U32.is_lt(y, e)))), Gc.And(N.Made.before(a, N.Prog.two(g), e), N.Piece.free(k, cl, p, n, c))), Gc.And(S.Link.is(a, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cl, u, a, p, n, c, k)))) ->
    Gc.Alt(Gc.And(Hp.Ex(U32, y => Gc.And(S.Link.is(x, N.Prog.two(g), G.At.epoch(), y), S.Yes(U32.is_lt(y, e)))), Gc.And(N.Made.before(x, N.Prog.two(g), e), N.Piece.free(k, St.Told(id, b, cl), p, n, c))), Gc.And(S.Link.is(x, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, T.Tasks(1n+k, ts), said, St.Told(id, b, cl), w, x, p, n, c, k))):
  match se h:
    case _ Inl{Tuple{Tuple{+y, Tuple{a0, a1}}, Tuple{a2, a3}}}:
      Inl{((y, (Gs.link(N.Prog.two(g), a, x, 47n, y, ma, {==}, {==}, a0), a1)), (Gs.made(N.Prog.two(g), a, x, e, ma, a2), free(id, b, k, cl, p, n, c, a3)))}
    case Tuple{Tuple{+hw, +hr}, Tuple{+ro, Tuple{+tw, Tuple{Tuple{+fi, +re}, Tuple{+hs, +bu}}}}} Inr{Tuple{a0, Tuple{a1, Tuple{a2, Tuple{_, a4}}}}}:
      +two = N.Prog.two(g)
      +t0 = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +l = {1n+k : Nat}
      Inr{(Gs.link(two, a, x, 47n, e, ma, {==}, {==}, a0), (Gs.full(two, a, x, ma, a1), ((%notes(id, b, cl) : N.Echo.now(t0, 2n+k, two, x, w, _, T.Tasks(l, ts), said); Fw.echo(t0, 2n+k, two, x, w, N.Cells.notes(cl), ts, T.Tasks(l, ts), said, Ts.few(ts, l), echo(g, l, id, b, cl, St.Told(id, b, cl), u, w, q, s, r, e, wd, 2n+k, K.le.refl(2n+k), hw, hr, held(g, cl, u, id, b, t, hs), St.recs(g, id, b, t, cl, u, bs, ds, w, fi, re, hs), bu, ts, said, a, x, ma, a2))),
        (Inr{Inl{ze}}, piece(g, e, k, id, b, t, cl, u, bs, ds, w, a, v, v1, x, p, n, c, S.Nats.has(S.Tasks.lanes(ts), l), S.Nats.has(S.Tasks.lanes(T.Tasks(l, ts)), l), ro, tw, fi, va, vv, hs, wr, m, ma, sh, rd, a4)))))}

# LEMMA
def slot(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +id: Nat, +b: Bool, +t: U32, +cl: S.Cells, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +v1: Mm.Buffers, +se: Given(g, r, wd, k, id, b, t, cl, u, bs, ds, w), +vv: S.View.of(u, 1n+k, N.Prog.two(g), v), +wr: Wrote(N.Prog.two(g), 1n+k, id, b, u, ds, v, v1), +rd: Ready(g, k, cl, v, S.Nats.has(S.Tasks.lanes(ts), 1n+k)),
  fr: Gv.Freed(N.Prog.two(g), 1n+k, v1, w), h: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cl, u, p, n, c)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, T.Tasks(1n+k, ts), said, St.Told(id, b, cl), w, p, n, c, k):
  match fr h:
    case Tuple{+x, Tuple{+vx, Tuple{Tuple{+m, +sh}, +ze}}} Tuple{+a, Tuple{Tuple{+va, Tuple{+st, +bk}}, +kn}}:
      +two = N.Prog.two(g)
      +ma = {sim(two, 1n+k, id, b, u, ds, a, v, v1, x, va, wr, m) : Gs.Sim(two, a, x)}
      (x, ((vx, (Gs.control(two, a, x, 0n, 0, ma, {==}, {==}, st), Gs.blank(N.Prog.nums(g), two, a, x, Nt.Wd.raw{Nil{}}, ma, bk))),
        knows(g, q, s, r, e, wd, k, id, b, t, cl, u, bs, ds, w, ts, said, p, n, c, v, v1, a, x, se, va, vv, wr, m, ma, sh, ze, rd, kn)))
