import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# A lane without work, the whole of it
# ====================================
#
# From the first code of the shader to the last one, as the host starts it.

def Xs() -> Data:
  List<&2, U32>

# what the state says of the lane l, which reads the bank b. e: the epoch. u: how many lanes the dispatch before had, wn: how many this one has. z: the size of control
def Asleep(+xs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +u: Nat, +wn: Nat, +z: U32) -> Data:
  K.P2(Rd.Fit(bs, two, z), K.P2({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Bn.Bank.of(bs, two, b, l), K.P2(Rd.Told(bs, two, b, e, u), K.P2(Rd.Boards(xs, bs, two, b, e, u, wn), Rd.Rests(bs, two, l, e))))))

# what the host puts there, as Fits of ../../Machine/proofs/width_text.bend
def Host(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers) -> Data:
  K.P2(Li.Le(1n, n), K.P2({Nu.fits(Nm.n32(), n) == True{} : Bool}, K.P2(Li.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size)), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})))

def host(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, h: Host(n, size, two, bs)) -> Wt.Fits(n, size, two, bs):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, +d}}}:
      (a, (b, (c, d)))

def host.two(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, h: Host(n, size, two, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, +d}}}:
      d

def asleep.fit(+xs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +u: Nat, +wn: Nat, +z: U32, h: Asleep(xs, bs, two, l, b, e, u, wn, z)) -> Rd.Fit(bs, two, z):
  match h:
    case Tuple{+a, _}:
      a

# what the program code says stays
def code.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, p: Ck.Put(bs, cs, two, l), h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match p:
    case Tuple{+y, +w}:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Wr.other(bs, 0, Gr.U(Ck.Clock(two, l)), y, cs, 3, 4, w, {==}), h)

def size.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, p: Ck.Put(bs, cs, two, l)) -> {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}:
  match p:
    case Tuple{+y, +w}:
      Wr.size(bs, 0, Gr.U(Ck.Clock(two, l)), y, cs, 0, w)

# all of it stays
def asleep(+xs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Ck.Put(bs, cs, two, l), +b: Bool, +e: U32, +u: Nat, +wn: Nat, +z: U32, +u64: Li.Le(u, 64n), h: Asleep(xs, bs, two, l, b, e, u, wn, z)) -> Asleep(xs, cs, two, l, b, e, u, wn, z):
  match h:
    case Tuple{+a, Tuple{+g, Tuple{+bk, Tuple{+to, Tuple{+bo, +re}}}}}:
      (Ck.fit(bs, cs, two, z, size.kept(bs, cs, two, l, p), a), (code.kept(bs, cs, two, l, p, g), (Ck.bank(bs, cs, two, l, f30, l1, lt, p, b, bk), (Ck.told(bs, cs, two, l, f30, l1, lt, p, b, e, u, to), (Ck.boards(xs, bs, cs, two, l, f30, l1, lt, p, b, e, u, wn, u64, bo), Ck.rests(bs, cs, two, l, f30, l1, lt, p, e, re))))))

# the word jn of another lane is not the clock
def far(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Ck.Put(bs, cs, two, l), +jn: Nat, +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two)))) -> Ce.Kept(bs, cs, 0, Gr.U(jn)):
  Ck.kept(bs, cs, two, l, f30, l1, lt, p, jn, K.le.trans(jn, Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), K.le.trans(jn, 1n+jn, Nat.mul(64n, Sl.Slice.size(two)), K.le.succ(jn, jn, K.le.refl(jn)), hj), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)), Ap.ne(l, two, jn, Nat.add(Sl.Slice.links(two), 23n), Wd.links.in(two, 23n, {==}), Ap.may.link(two, 23n), o))

def turns(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Ck.Put(bs, cs, two, l), +tn: U32, +h: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>}:
  Nw.read.kept(bs, cs, 2, 2, tn, {==}, far(bs, cs, two, l, f30, l1, lt, p, 2n, Wd.before(two, l, 2n, l1, {==}), K.le.trans(3n, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), {==}, Wd.slice.most(two))), h)

# what it leaves, from the memory before its clock on
def over(+m: Maybe<&2, Me.St>, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +p: Ck.Put(bs, cs, two, l), +b: Bool, +e: U32, +j: U32, k: Ce.Kept(bs, cs, 0, j), h: Rd.Ends(m, two, l, b, e, cs, j)) -> Rd.Ends(m, two, l, b, e, bs, j):
  match k h:
    case Tuple{+k1, +k2} Tuple{+br, Tuple{+fg, Tuple{+qt, Tuple{+ws, Tuple{+ds, Tuple{+run, Tuple{+al, Tuple{+a1, +a2}}}}}}}}:
      (br, (fg, (qt, (ws, (ds, (run, ((%Ck.board(b, bs, cs, two, l, f30, l1, lt, p) : V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, _, fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); (%Ck.link(bs, cs, two, l, f30, l1, lt, p, 48n, {==}, {==}) : V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(_, 1), br, Ls.Get(cs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); (%Ck.own(bs, cs, two, l, f30, l1, lt, p, 0n, {==}) : V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), _, U32.xor(Ls.Get(cs, two, l, 1n, 48), 1), br, Ls.Get(cs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); (%Ck.link(bs, cs, two, l, f30, l1, lt, p, 86n, {==}, {==}) : V.All(Wd.Left(b, e, _, Ls.Get(cs, two, l, 0n, 0), U32.xor(Ls.Get(cs, two, l, 1n, 48), 1), br, Ls.Get(cs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds); al)))), (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(cs, 0, j), Me.Read(bs, 0, j), a1, k1), Equal.trans(Maybe<&2, U32>, Wr.Size(ds, 0), Wr.Size(cs, 0), Wr.Size(bs, 0), a2, k2)))))))))

# the variables at Group.start
def Kept.vars(+n: Nat) -> L.Sets():
  [L.Known{G.On(), 1}, L.Known{G.Aside(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Late.var(), 0}, L.Known{G.Vars(), Gr.U(Wt.Wide(n))}]

def vars(+ws: Xs(), +two: Nat, +l: Nat, +tn: U32, +n: Nat, +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(l)), h: L.Has.all(Kept.vars(n), ws)) -> L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(Wt.Wide(n))), Y.Areas(two)), Pe.Starts(two, l, tn, ws)):
  match h:
    case Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, _}}}}}}:
      (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))), r, {==}, {==}), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Me(), Gr.U(l), r, {==}, {==}), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Turns(), tn, r, {==}, {==}), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.On(), 1, r, {==}, h1), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, Pr.Peer.parent_bit(), Bn.Highest(l), r, {==}, hb), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Aside(), 0, r, {==}, h2), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Fail(), 0, r, {==}, h3), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Wish(), 0, r, {==}, h4), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Late.var(), 0, r, {==}, h5), (L.knows([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, G.Vars(), Gr.U(Wt.Wide(n)), r, {==}, h6), Unit{}))))))))))

def small(+l: Nat, +lt: Li.Le(1n+l, 64n)) -> Se.Small(l):
  K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), lt), {==})

# from Group.start on
def awake(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +b: Bool, +e: U32, +z: U32, +jn: Nat, h: Asleep(xs, bs, two, l, b, e, u, wn, z), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(wn)), Y.Areas(two)), vs), +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two)))) -> Rd.Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, e, bs, Gr.U(jn)):
  match h:
    case Tuple{+ft, Tuple{+g4, Tuple{+bk, Tuple{+to, Tuple{+bo, +re}}}}}:
      Rd.run(k0, u, xs, vs, bs, two, l, wn, tn, b, e, z, jn, ft, g4, bk, to, bo, r, ha, hw, w64, u64, l1, o, hj, re)

# after its clock: ws are the variables, cs the memory
def from.clock(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +jn: Nat, +fn: Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), +ws: Xs(), +cs: Mm.Buffers, +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(l)), +hv: L.Has.all(Kept.vars(n), ws), +p: Ck.Put(bs, cs, two, l), +run: {Me.Code.run(Pe.Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Rd.Ends(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, Gr.U(jn)):
  +w64 = Wi.wide.le(n)
  +lt = K.le.trans(1n+l, Wt.Wide(n), 64n, hw, w64)
  +f30 = Rd.fit.fits(bs, two, size, asleep.fit(xs, bs, two, l, b, e, u, Wt.Wide(n), size, hs))
  +vs = Pe.Starts(two, l, tn, ws)
  +g3 = code.kept(bs, cs, two, l, p, host.two(n, size, two, bs, fn))
  +w1 = Pe.wide(n, size, two, l, tn, bs, cs, ws, hl, K.le.lt(l, Wt.Wide(n), hw), host(n, size, two, bs, fn), run, Pl.mul(l, Sl.Slice.size(two), small(l, lt)), g3, turns(bs, cs, two, l, f30, l1, lt, p, tn, ht))
  %Equal.sym(Maybe<&2, Me.St>, Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), Wh.Whole(9n+k0, Gr.U(l), vs, cs), Pe.whole(9n+k0, n, size, two, l, tn, bs, cs, ws, w1)) : Rd.Ends(_, two, l, b, e, bs, Gr.U(jn))
  over(Wh.Whole(9n+k0, Gr.U(l), vs, cs), bs, cs, two, l, f30, l1, lt, p, b, e, Gr.U(jn), far(bs, cs, two, l, f30, l1, lt, p, jn, o, hj),
    awake(k0, u, xs, vs, cs, two, l, Wt.Wide(n), tn, b, e, size, jn, asleep(xs, bs, cs, two, l, f30, l1, lt, p, b, e, u, Wt.Wide(n), size, u64, hs), L.room.puts([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(l)}], ws, r), vars(ws, two, l, tn, n, r, hb, hv), hw, w64, u64, l1, o, hj))

def clocked(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +jn: Nat, +fn: Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), +x: U32, +pe: Pe.Peers(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x), c: Wr.Can(bs, 0, Gr.U(Ck.Clock(two, l)), Pe.found.y(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe)))) -> Rd.Ends(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, Gr.U(jn)):
  match c:
    case Tuple{+cs, +w}:
      +ws = Pe.found.ws(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe))
      +run = Pe.found.run(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe), cs, w)
      from.clock(k0, n, size, two, l, u, xs, b, e, tn, bs, jn, fn, hw, hl, ht, hs, u64, l1, o, hj, ws, cs, Ro.room(Pe.Began(), Gr.U(l), 0, 0, Wt.Began(n, size), bs, ws, cs, {==}, run), Pe.found.bit(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe)),
        Pe.founds(Kept.vars(n), Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), (Pe.found.y(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe)), w), run)

def peers(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +jn: Nat, +fn: Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), x: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, l, 23n, x)>, c: @+y: U32 -> Wr.Can(bs, 0, Gr.U(Ck.Clock(two, l)), y)) -> Rd.Ends(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, Gr.U(jn)):
  match x:
    case Tuple{+x, +hx}:
      +pe = {(K.le.lt(l, 64n, K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n))), ({==}, ({==}, (host.two(n, size, two, bs, fn), hx)))) : Pe.Peers(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x)}
      clocked(k0, n, size, two, l, u, xs, b, e, tn, bs, jn, fn, hw, hl, ht, hs, u64, l1, o, hj, x, pe, c(Pe.found.y(Wt.Began(n, size), bs, two, l, Pe.found(Wt.Began(n, size), bs, two, l, Gr.U(Wt.Wide(n)), x, pe))))

# a word of the slices can be written
def there(+bs: Mm.Buffers, +two: Nat, +z: U32, +i: Nat, f: Fi.Fine(bs, two, z), +h: Li.Le(1n+i, Nat.mul(64n, Sl.Slice.size(two)))) -> Wr.In(bs, 0, Gr.U(i)):
  match f:
    case Tuple{+s, Tuple{+le, +small}}:
      +n = Nat.mul(64n, Sl.Slice.size(two))
      +fi = Nu.fits.le(Nm.n30(), i, n, K.le.trans(i, 1n+i, n, K.le.succ(i, i, K.le.refl(i)), h), small)
      +e = {Nu.fits.eq(Nm.n32(), i, Nu.fits.more(Nm.n30(), 2n, i, fi)) : {U32.to_nat(Gr.U(i)) == i : Nat}}
      (z, (s, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), z), Fr.lt.pow30(i, fi), (%Equal.sym(Bool, U32.is_lt(Gr.U(i), z), Nat.is_lt(U32.to_nat(Gr.U(i)), U32.to_nat(z)), Na.lt.to(Gr.U(i), z)) : {_ == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(Gr.U(i)), i, e) : {Nat.is_lt(_, U32.to_nat(z)) == True{} : Bool}; K.le.lt(i, U32.to_nat(z), K.le.trans(1n+i, n, U32.to_nat(z), h, le))))))

# LEMMA. A lane without work comes to its end. It shows a quiet board, turns its parity, and has nothing to do in the epoch e; the word jn of another lane is as before
def lane(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +jn: Nat, +fn: Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two)))) -> Rd.Ends(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, Gr.U(jn)):
  +g = Rd.fit.fine(bs, two, size, asleep.fit(xs, bs, two, l, b, e, u, Wt.Wide(n), size, hs))
  +hc = Ls.inside(l, two, Nat.add(Sl.Slice.links(two), 23n), K.le.trans(1n+l, Wt.Wide(n), 64n, hw, Wi.wide.le(n)), Wd.links.in(two, 23n, {==}))
  peers(k0, n, size, two, l, u, xs, b, e, tn, bs, jn, fn, hw, hl, ht, hs, u64, l1, o, hj, Fi.read(bs, two, size, Ck.Clock(two, l), g, hc), +y => Wr.can(bs, 0, Gr.U(Ck.Clock(two, l)), y, there(bs, two, size, Ck.Clock(two, l), g, hc)))
