# The first lane before its start
# ===============================
#
# The shader finds its peers, writes the clock of the lane and begins Group.start: as ./lanes_idle_lane.bend for a lane without work.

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
import ./lanes_idle_lane.bend as Ll
import ../../Machine/proofs/lens.bend as Lns
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/idle_fair.bend as Ifr
import ../../Machine/proofs/together.bend as Tg
import ./lanes_boots_opening.bend as Og

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# Which words stay
# ----------------

def kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +j: Nat, +fs: Bw.Fits(Sl.Slice.size(two)), +fj: Bw.Fits(j), +ne: {Nat.is_eq(j, Ap.Off(two, 1n, 23)) == False{} : Bool}, p: Ck.Put(bs, cs, two, 0n)) -> Ce.Kept(bs, cs, 0, Gr.U(j)):
  +x = Ap.Off(two, 1n, 23)
  +hi = Ap.off.in(two, 1n, 23, {==})
  +fx = Nu.fits.le(Nm.n32(), x, Sl.Slice.size(two), K.le.trans(x, 1n+x, Sl.Slice.size(two), K.le.succ(x, x, K.le.refl(x)), hi), fs)
  Ck.kept.of(bs, cs, two, 0n, Gr.U(j), (%Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(x)), False{}, Pp.other.word(j, x, fj, fx, ne)) : {Bool.not(U32.is_eq(0, 0)) || Bool.not(_) == True{} : Bool}; {==}), p)

def far(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: U32, +j: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, p: Ck.Put(bs, cs, two, 0n)) -> Ce.Kept(bs, cs, b, j):
  match p:
    case Tuple{+y, +h}:
      (Wr.other(bs, 0, Gr.U(Ck.Clock(two, 0n)), y, cs, b, j, h, Bw.far(b, Gr.U(Ck.Clock(two, 0n)), j, o)), Wr.size(bs, 0, Gr.U(Ck.Clock(two, 0n)), y, cs, b, h))

# The run up to the start
# -----------------------

# what the variables are before the clock
def Known(+n: Nat) -> L.Sets():
  [L.Known{G.On(), 1}, L.Known{G.Vars(), Gr.U(Wt.Wide(n))}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Late.var(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Flat(), 0}, L.Known{G.T2(), 0}, L.Known{G.U0(), 0}, L.Known{G.FL(), 0}, L.Known{G.FH(), 0}, L.Known{G.Watch(), 0}]

def Firsts(+tn: U32) -> L.Sets():
  [L.Known{G.Turns(), tn}, L.Known{G.Base(), 0}, L.Known{G.Me(), 0}]

def vars(+ws: Vs(), +two: Nat, +tn: U32, +n: Nat, +b: Bool, +q: Bool, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), 0), h: L.Has.all(Known(n), ws)) -> L.Has.all(V.Un(De.Before(two, b, q, tn, Gr.U(Wt.Wide(n)), 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), Pe.Starts(two, 0n, tn, ws)):
  match h:
    case Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+i1, Tuple{+i2, Tuple{+i3, Tuple{+i4, _}}}}}}}}}}}}}:
      (L.knows(Firsts(tn), ws, G.Base(), 0, r, {==}, {==}), (L.knows(Firsts(tn), ws, G.Me(), 0, r, {==}, {==}), (L.knows(Firsts(tn), ws, G.Turns(), tn, r, {==}, {==}), (L.knows(Firsts(tn), ws, G.On(), 1, r, {==}, h1), (L.knows(Firsts(tn), ws, Pr.Peer.parent_bit(), 0, r, {==}, hb), (L.knows(Firsts(tn), ws, G.Vars(), Gr.U(Wt.Wide(n)), r, {==}, h2), (L.knows(Firsts(tn), ws, G.Fail(), 0, r, {==}, h3), (L.knows(Firsts(tn), ws, G.Goes(), 0, r, {==}, h4), (L.knows(Firsts(tn), ws, G.Again(), 0, r, {==}, h5), (L.knows(Firsts(tn), ws, G.Late.var(), 0, r, {==}, h6), (L.knows(Firsts(tn), ws, G.Wish(), 0, r, {==}, h7), (L.knows(Firsts(tn), ws, G.Flat(), 0, r, {==}, h8), (L.knows(Firsts(tn), ws, G.T2(), 0, r, {==}, h9), (L.knows(Firsts(tn), ws, G.U0(), 0, r, {==}, i1), (L.knows(Firsts(tn), ws, G.FL(), 0, r, {==}, i2), (L.knows(Firsts(tn), ws, G.FH(), 0, r, {==}, i3), (L.knows(Firsts(tn), ws, G.Watch(), 0, r, {==}, i4), Unit{})))))))))))))))))

# as many variables as at the begin of the dispatch
def Long(+n: Nat, +size: U32, +vs: Vs()) -> Data:
  {List.length(&2, U32, vs) == List.length(&2, U32, Wt.Vars(n, size)) : Nat}

def puts.len(us: L.Sets(), +vs: Vs()) -> {List.length(&2, U32, L.Puts(us, vs)) == List.length(&2, U32, vs) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{L.Known{+i, +x}, +rest}:
      Equal.trans(Nat, List.length(&2, U32, Me.With(U32, L.Puts(rest, vs), i, 0, x)), List.length(&2, U32, L.Puts(rest, vs)), List.length(&2, U32, vs), Lns.with(L.Puts(rest, vs), i, 0, x), puts.len(rest, vs))

def began.len(+n: Nat, +size: U32) -> {List.length(&2, U32, Wt.Began(n, size)) == List.length(&2, U32, Wt.Vars(n, size)) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, Wt.Began(n, size)), List.length(&2, U32, Me.With(U32, Wt.Vars(n, size), G.On(), 0, 1)), List.length(&2, U32, Wt.Vars(n, size)),
    Lns.with(Me.With(U32, Wt.Vars(n, size), G.On(), 0, 1), G.Vars(), 0, Gr.U(Wt.Wide(n))), Lns.with(Wt.Vars(n, size), G.On(), 0, 1))

def shape.len(vs: Vs()) -> {List.length(&2, U32, Gt.Shape(vs)) == List.length(&2, U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, Gt.Shape(rest)), List.length(&2, U32, rest), shape.len(rest))

def len.same(+us: Vs(), +vs: Vs(), +e: {Gt.Shape(us) == Gt.Shape(vs) : Vs()}) -> {List.length(&2, U32, us) == List.length(&2, U32, vs) : Nat}:
  %shape.len(us) : {_ == List.length(&2, U32, vs) : Nat}
  %shape.len(vs) : {List.length(&2, U32, Gt.Shape(us)) == _ : Nat}
  %e : {List.length(&2, U32, Gt.Shape(us)) == List.length(&2, U32, _) : Nat}
  {==}

def begun.len(+n: Nat, +size: U32, +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +run: {Me.Code.run(Pe.Began(), 0, 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Mst()}) -> {List.length(&2, U32, ws) == List.length(&2, U32, Wt.Began(n, size)) : Nat}:
  len.same(ws, Wt.Began(n, size), Bl.shape.run(Pe.Began(), 0, 0, 0, Wt.Began(n, size), bs, Gt.Shape(Wt.Began(n, size)), Me.St{ws, cs}, run, {==}))

def puts.long(+n: Nat, +size: U32, +two: Nat, +tn: U32, +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +run: {Me.Code.run(Pe.Began(), 0, 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Mst()}) -> Long(n, size, Pe.Starts(two, 0n, tn, ws)):
  Equal.trans(Nat, List.length(&2, U32, Pe.Starts(two, 0n, tn, ws)), List.length(&2, U32, ws), List.length(&2, U32, Wt.Vars(n, size)), puts.len(Firsts(tn), ws),
    Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, Wt.Began(n, size)), List.length(&2, U32, Wt.Vars(n, size)), begun.len(n, size, bs, ws, cs, run), began.len(n, size)))

# WHERE THE START BEGINS. vs, cs: the variables, and the buffers with the clock of the lane
# the first code, from the start on, touches only what is in the zones
def Goes(+two: Nat, +n: Nat, +b: Bool, +q: Bool, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  @+vs: Vs() -> @+cs: Mm.Buffers -> Ck.Put(bs, cs, two, 0n) -> L.Room(vs) -> L.Has.all(V.Un(De.Before(two, b, q, tn, Gr.U(Wt.Wide(n)), 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), vs) -> Zo.Inside(Tg.Code.touches(Ifr.Start(), 0, 0, 0, vs, cs), zs)

def Begun(+n: Nat, +size: U32, +vs: Vs(), +cs: Mm.Buffers, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  K.P2({Me.Code.run(Lu.Begin(), 0, 0, 0, Wt.Vars(n, size), bs) == Me.Code.run(Ifr.Start(), 0, 0, 0, vs, cs) : Mst()}, Zo.Inside(Tg.Code.touches(Lu.Begin(), 0, 0, 0, Wt.Vars(n, size), bs), zs))

def Started(+two: Nat, +n: Nat, +size: U32, +k: Nat, +b: Bool, +q: Bool, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  Sigma<&2, &2, Vs(), vs => Sigma<&2, &2, Mm.Buffers, cs => K.P2({Pe.Shader(k, 0, Wt.Vars(n, size), bs) == Wh.Whole(k, 0, vs, cs) : Mst()}, K.P2(Ck.Put(bs, cs, two, 0n), K.P2(K.P2(L.Room(vs), Long(n, size, vs)), K.P2(L.Has.all(V.Un(De.Before(two, b, q, tn, Gr.U(Wt.Wide(n)), 0, 0, 0, pc, kp, ax, sp, ac), Y.Areas(two)), vs), Begun(n, size, vs, cs, bs, zs)))))>>

def from.clock(+two: Nat, +n: Nat, +size: U32, +k: Nat, +b: Bool, +q: Bool, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +zs: Zo.Zones(), +sd: Og.Sides(zs, 0n, two), go: Goes(two, n, b, q, tn, pc, kp, ax, sp, ac, bs, zs), +fs: Bw.Fits(Sl.Slice.size(two)), +fn: Ll.Host(n, size, two, bs), +hw: Li.Le(1n, Wt.Wide(n)), +hl: Li.Le(1n, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(0n)), +hv: L.Has.all(Known(n), ws), +p: Ck.Put(bs, cs, two, 0n), +run: {Me.Code.run(Pe.Began(), 0, 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Mst()}) -> Started(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs):
  +h2 = kept(bs, cs, two, 2n, fs, {==}, {==}, p)
  +s64 = Pl.mul(0n, Sl.Slice.size(two), Ll.small(0n, {==}))
  +g3 = Ll.code.kept(bs, cs, two, 0n, p, Ll.host.two(n, size, two, bs, fn))
  +t3 = Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 2), Me.Read(bs, 0, 2), Some{tn}, K.p2.fst({Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, h2), ht)
  +w1 = Pe.wide(n, size, two, 0n, tn, bs, cs, ws, hl, K.le.lt(0n, Wt.Wide(n), hw), Ll.host(n, size, two, bs, fn), run, s64, g3, t3)
  +rr = L.room.puts(Firsts(tn), ws, r)
  +hb2 = vars(ws, two, tn, n, b, q, pc, kp, ax, sp, ac, r, hb, hv)
  (Pe.Starts(two, 0n, tn, ws), (cs, (Pe.whole(k, n, size, two, 0n, tn, bs, cs, ws, w1), (p, ((rr, puts.long(n, size, two, tn, bs, ws, cs, run)), (hb2, (w1, Og.begin(n, size, two, 0n, tn, ws, bs, cs, zs, hl, Ll.small(0n, {==}), s64, g3, t3, run, go(Pe.Starts(two, 0n, tn, ws))(cs)(p)(rr)(hb2), fn, sd))))))))

def clocked(+two: Nat, +n: Nat, +size: U32, +k: Nat, +b: Bool, +q: Bool, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +zs: Zo.Zones(), +sd: Og.Sides(zs, 0n, two), go: Goes(two, n, b, q, tn, pc, kp, ax, sp, ac, bs, zs), +fs: Bw.Fits(Sl.Slice.size(two)), +fn: Ll.Host(n, size, two, bs), +hw: Li.Le(1n, Wt.Wide(n)), +hl: Li.Le(1n, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +x: U32,
  +pe: Pe.Peers(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x), c: Wr.Can(bs, 0, Gr.U(Ck.Clock(two, 0n)), Pe.found.y(Wt.Began(n, size), bs, two, 0n, Pe.found(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe)))) -> Started(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs):
  match c:
    case Tuple{+cs, +w}:
      +ws = Pe.found.ws(Wt.Began(n, size), bs, two, 0n, Pe.found(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe))
      +run = Pe.found.run(Wt.Began(n, size), bs, two, 0n, Pe.found(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe), cs, w)
      from.clock(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs, sd, go, fs, fn, hw, hl, ht, ws, cs, Ro.room(Pe.Began(), 0, 0, 0, Wt.Began(n, size), bs, ws, cs, {==}, run), Pe.found.bit(Wt.Began(n, size), bs, two, 0n, Pe.found(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe)),
        Pe.founds(Known(n), Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))), (Pe.found.y(Wt.Began(n, size), bs, two, 0n, Pe.found(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe)), w), run)

def peers(+two: Nat, +n: Nat, +size: U32, +k: Nat, +b: Bool, +q: Bool, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +zs: Zo.Zones(), +sd: Og.Sides(zs, 0n, two), go: Goes(two, n, b, q, tn, pc, kp, ax, sp, ac, bs, zs), +fs: Bw.Fits(Sl.Slice.size(two)), +fn: Ll.Host(n, size, two, bs), +hw: Li.Le(1n, Wt.Wide(n)), +hl: Li.Le(1n, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, x: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, 0n, 23n, x)>,
  c: @+y: U32 -> Wr.Can(bs, 0, Gr.U(Ck.Clock(two, 0n)), y)) -> Started(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs):
  match x:
    case Tuple{+x, +hx}:
      +pe = {({==}, ({==}, ({==}, (Ll.host.two(n, size, two, bs, fn), hx)))) : Pe.Peers(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x)}
      clocked(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs, sd, go, fs, fn, hw, hl, ht, x, pe, c(Pe.found.y(Wt.Began(n, size), bs, two, 0n, Pe.found(Wt.Began(n, size), bs, two, 0n, Gr.U(Wt.Wide(n)), x, pe))))

# LEMMA. The first lane of a dispatch of n lanes comes to its start: only its clock is another one
def started(+two: Nat, +n: Nat, +size: U32, +k: Nat, +b: Bool, +q: Bool, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +zs: Zo.Zones(), +sd: Og.Sides(zs, 0n, two), go: Goes(two, n, b, q, tn, pc, kp, ax, sp, ac, bs, zs), +g: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +fn: Ll.Host(n, size, two, bs), +hw: Li.Le(1n, Wt.Wide(n)), +hl: Li.Le(1n, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}) ->
  Started(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs):
  +hc = Ls.inside(0n, two, Nat.add(Sl.Slice.links(two), 23n), {==}, Wd.links.in(two, 23n, {==}))
  peers(two, n, size, k, b, q, tn, pc, kp, ax, sp, ac, bs, zs, sd, go, fs, fn, hw, hl, ht, Fi.read(bs, two, size, Ck.Clock(two, 0n), g, hc), +y => Wr.can(bs, 0, Gr.U(Ck.Clock(two, 0n)), y, Ll.there(bs, two, size, Ck.Clock(two, 0n), g, hc)))
