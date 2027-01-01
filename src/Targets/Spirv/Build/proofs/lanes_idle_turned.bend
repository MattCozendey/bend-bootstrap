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
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_all.bend as Al
import ./lanes_idle_after.bend as Af
import ./lanes_idle_says.bend as Sa
import ../../Machine/proofs/banks_steps_text.bend as Bs
import ./lanes_boards.bend as Bo
import ../../Link/proofs/rel.bend as Lr
import ./lanes_boots_act.bend as Ac
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/only_control.bend as Oc
import ../../Machine/proofs/group_control.bend as Gc2
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# The state after a lane without work
# ===================================
#
# The clauses of the state of lanes_now.bend and lanes_boots.bend that speak of the slices, one by one, for the memory ds that the lane l leaves (After of ./lanes_idle_after.bend).

def Xs() -> Data:
  List<&2, U32>

# Its own words
# -------------

def own(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(ds, l, two, u), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), +i: Nat, +x: U32, +hi: Li.Le(1n+i, 128n), f: {V.Find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 1n, Gr.U(i)) == Some{Ar.Num{x}} : Maybe<&2, Ar.Val>}) -> S.Link.is(u, two, Gr.U(i), x):
  Ln.link(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), ds, two, l, Ln.Halves(two), u, i, x, Ln.halves(two), sm, vw, hi, al, f)

def find.new(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +br: U32, +fg: U32) -> {V.Find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 1n, Gr.U(Bt.Place(Bool.not(b), 0n))) == Some{Ar.Num{br}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def find.old(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +br: U32, +fg: U32) -> {V.Find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 1n, Gr.U(Bt.Place(b, 0n))) == Some{Ar.Num{Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def find.full(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +br: U32, +fg: U32) -> {V.Find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 1n, 87) == Some{Ar.Num{fg}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def some.word(+two: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two)))) -> {U32.is_lt(0, Gr.U(Sl.Slice.size(two))) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(0n), Gr.U(Sl.Slice.size(two))), Nat.is_lt(0n, Sl.Slice.size(two)), True{}, Wi.lt.word(0n, Sl.Slice.size(two), {==}, f), {==})

# its status
def status(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(ds, l, two, u), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), +hy: {Ls.Get(bs, two, l, 0n, 0) == 0 : U32}) -> N.Status.right(u):
  match vw:
    case Tuple{+w, _}:
      +e0 = {Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(ds, 0, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0)), Some{Ls.Get(bs, two, l, 0n, 0)}, Sc.word.at(u, ds, Gr.U(Nat.mul(l, Sl.Slice.size(two))), Sl.Slice.size(two), 0, Ln.fits(two, sm), some.word(two, Ln.fits(two, sm)), w),
        K.p2.fst({Me.Read(ds, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0n, 0)) == Some{Ls.Get(bs, two, l, 0n, 0)} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 0) == True{} : Bool}, V.find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 0n, 0, Ar.Num{Ls.Get(bs, two, l, 0n, 0)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, {==}))) : S.Control.is(u, 0, Ls.Get(bs, two, l, 0n, 0))}
      %hy : S.Control.is(u, 0, _)
      e0

def full(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(ds, l, two, u), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), h: Gc.Alt({fg == 0 : U32}, {fg == 1 : U32})) -> N.Full.right(two, u):
  match h:
    case Inl{+g}:
      Inl{(%g : S.Link.is(u, two, 87, _); own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 87n, fg, {==}, find.full(b, bs, two, l, e, br, fg)))}
    case Inr{+g}:
      Inr{(%g : S.Link.is(u, two, 87, _); own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 87n, fg, {==}, find.full(b, bs, two, l, e, br, fg)))}

# it knows the epoch, and has nothing to do
def rests(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(ds, l, two, u), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), +hm: S.Yes(U32.is_lt(Ls.Get(bs, two, l, 1n, 86), U32.inc(e))), +hg: Gc.Alt({fg == 0 : U32}, {fg == 1 : U32})) -> Ac.Ages(u, two, e):
  Inr{(own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 47n, e, {==}, {==}), (full(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, hg), (own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 104n, 0, {==}, {==}), ((own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 17n, 0, {==}, {==}), (own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 44n, 0, {==}, {==}), own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 45n, 0, {==}, {==}))), (Ls.Get(bs, two, l, 1n, 86), (own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, 86n, Ls.Get(bs, two, l, 1n, 86), {==}, {==}), hm))))))}

# All lanes
# ---------

def Lane(+nn: Lr.Nums, +bs: Mm.Buffers, +two: Nat, +e: U32, +q: Nat) -> Data:
  Sigma<&2, &2, Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, q, two, v), Ac.Sound(nn, v)), Ac.Ages(v, two, e))>

def half(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +p: Nat, +hp: Li.Le(1n+p, Sl.Slice.size(two)), vo: S.View.of(bs, l, two, v), vw: S.View.of(ds, l, two, u), +k: Af.Same.word(bs, ds, Nat.add(Nat.mul(l, Sl.Slice.size(two)), p))) -> {Me.Read(u, 0, U32.from_nat(p)) == Me.Read(v, 0, U32.from_nat(p)) : Maybe<&2, U32>}:
  (wo, _) = vo
  (wn, _) = vw
  +m = Nat.mul(l, Sl.Slice.size(two))
  +z = Sl.Slice.size(two)
  +lt = {Equal.trans(Bool, U32.is_lt(Gr.U(p), Gr.U(z)), Nat.is_lt(p, z), True{}, Wi.lt.word(p, z, Nu.fits.le(Nm.n32(), p, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), hp), f), f), K.le.lt(p, z, hp)) : {U32.is_lt(Gr.U(p), Gr.U(z)) == True{} : Bool}}
  %Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nu.u32.from(p)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(ds, 0, U32.add(Gr.U(m), Gr.U(p))), Me.Read(v, 0, Gr.U(p)), Sc.word.at(u, ds, Gr.U(m), z, Gr.U(p), f, lt, wn),
    Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, U32.add(Gr.U(m), Gr.U(p))), Me.Read(bs, 0, U32.add(Gr.U(m), Gr.U(p))), Me.Read(v, 0, Gr.U(p)), (%Equal.sym(U32, U32.add(Gr.U(m), Gr.U(p)), Gr.U(Nat.add(m, p)), Gr.add.nat(m, p)) : {Me.Read(ds, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}; k),
      Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(Gr.U(m), Gr.U(p))), Sc.word.at(v, bs, Gr.U(m), z, Gr.U(p), f, lt, wo))))

# whether they are among the first 128 words
def Low(ps: List<&2, Nat>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      Nat.is_lt(p, 128n) && Low(rest)

# the words that stay in the slice stay in the view
def halves(ps: List<&2, Nat>, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +y: {Low(ps) == True{} : Bool}, +vo: S.View.of(bs, l, two, v), +vw: S.View.of(ds, l, two, u), h: Af.Some.kept(ps, Nat.mul(l, Sl.Slice.size(two)), bs, ds)) -> Ac.Alikes(ps, v, u):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Tuple{k, more}:
      (half(bs, ds, two, l, v, u, f, p, K.le.trans(1n+p, 128n, Sl.Slice.size(two), K.lt.le(p, 128n, K.and.l(Nat.is_lt(p, 128n), Low(rest), y)), {==}), vo, vw, k), halves(rest, bs, ds, two, l, v, u, f, K.and.r(Nat.is_lt(p, 128n), Low(rest), y), vo, vw, more))

def lane.new(+nn: Lr.Nums, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +sm: Sw.Small(two), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), +hy: {Ls.Get(bs, two, l, 0n, 0) == 0 : U32}, +hm: S.Yes(U32.is_lt(Ls.Get(bs, two, l, 1n, 86), U32.inc(e))), +hg: Gc.Alt({fg == 0 : U32}, {fg == 1 : U32}), +kp: Af.Some.kept(Ac.Halves(), Nat.mul(l, Sl.Slice.size(two)), bs, ds), ol: Lane(nn, bs, two, e, l), h: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, l, two, u)>) -> Lane(nn, ds, two, e, l):
  match ol h:
    case Tuple{+v, Tuple{Tuple{+vo, Tuple{_, +bo}}, _}} Tuple{+u, +vw}:
      (u, ((vw, (status(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, hy), Ac.blank(nn, v, u, halves(Ac.Halves(), bs, ds, two, l, v, u, Ln.fits(two, sm), {==}, vo, vw, kp), bo))), rests(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, hm, hg)))

def lane.old(+nn: Lr.Nums, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +q: Nat, +hq: Li.Le(1n+q, 64n), +ne: {Nat.is_eq(q, l) == False{} : Bool}, +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), h: Lane(nn, bs, two, e, q)) -> Lane(nn, ds, two, e, q):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, +r}, +a}}:
      (v, ((Af.view(q, l, two, v, bs, ds, hq, ne, s, st, vw), r), a))

def lane.if(z: Bool, +nn: Lr.Nums, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +q: Nat, +ez: {Nat.is_eq(q, l) == z : Bool}, +hq: Li.Le(1n+q, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), +nw: Lane(nn, ds, two, e, l), h: Lane(nn, bs, two, e, q)) -> Lane(nn, ds, two, e, q):
  match z:
    case True{}:
      %Equal.sym(Nat, q, l, K.eq.nat(q, l, ez)) : Lane(nn, ds, two, e, _)
      nw
    case False{}:
      lane.old(nn, bs, ds, two, l, e, q, hq, ez, s, st, h)

def lanes(k: Nat, +nn: Lr.Nums, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +hk: Li.Le(1n+k, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), +nw: Lane(nn, ds, two, e, l), h: Ac.Quiet(k, nn, two, e, bs)) -> Ac.Quiet(k, nn, two, e, ds):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+x, more}:
      (lane.if(Nat.is_eq(1n+p, l), nn, bs, ds, two, l, e, 1n+p, {==}, hk, s, st, nw, x), lanes(p, nn, bs, ds, two, l, e, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), s, st, nw, more))

def word.old(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +w: U32, h: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)) -> {Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))) == w : U32}:
  match b h:
    case True{} +h:
      Rd.slot(bs, two, l, 114n, w, h)
    case False{} +h:
      Rd.slot(bs, two, l, 109n, w, h)

# The boards
# ----------

# that for the next dispatch
def board.new(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +sm: Sw.Small(two), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), +q: Sh2.Quiet(br, e), h: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, l, two, u)>) -> N.Board.quiet(ds, two, Me.Bit(Bool.not(b)), e, l):
  match h:
    case Tuple{+u, +vw}:
      (u, (vw, (br, ((%Equal.sym(U32, U32.add(109, U32.mul(5, Me.Bit(Bool.not(b)))), Gr.U(Bt.Place(Bool.not(b), 0n)), Bo.place.zero(Bool.not(b))) : S.Link.is(u, two, _, br); own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, Bt.Place(Bool.not(b), 0n), br, Nw.place.in(Bool.not(b)), find.new(b, bs, two, l, e, br, fg))), Inr{q}))))

# and that of the last one, which it has as it was
def board.old(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +sm: Sw.Small(two), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), o: N.Board.quiet(bs, two, Me.Bit(b), e, l), h: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, l, two, u)>) -> N.Board.quiet(ds, two, Me.Bit(b), e, l):
  match o h:
    case Tuple{+v, Tuple{+vo, Tuple{+w, Tuple{+k, +a}}}} Tuple{+u, +vw}:
      +f = Ln.fits(two, sm)
      +e0 = {word.old(b, bs, two, l, w, Sw.link.slot(bs, l, two, v, Bt.Place(b, 0n), w, f, vo, (%Bo.place.zero(b) : S.Link.is(v, two, _, w); k))) : {Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))) == w : U32}}
      (u, (vw, (w, ((%Equal.sym(U32, U32.add(109, U32.mul(5, Me.Bit(b))), Gr.U(Bt.Place(b, 0n)), Bo.place.zero(b)) : S.Link.is(u, two, _, w); own(bs, ds, two, l, b, e, br, fg, u, sm, vw, al, Bt.Place(b, 0n), w, Nw.place.in(b), (%e0 : {V.Find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 1n, Gr.U(Bt.Place(b, 0n))) == Some{Ar.Num{_}} : Maybe<&2, Ar.Val>}; find.old(b, bs, two, l, e, br, fg)))), a))))

def board.other(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +e: U32, +q: Nat, +hq: Li.Le(1n+q, 64n), +ne: {Nat.is_eq(q, l) == False{} : Bool}, +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), h: N.Board.quiet(bs, two, r, e, q)) -> N.Board.quiet(ds, two, r, e, q):
  match h:
    case Tuple{+v, Tuple{+vw, +more}}:
      (v, (Af.view(q, l, two, v, bs, ds, hq, ne, s, st, vw), more))

def board.if(z: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +e: U32, +q: Nat, +ez: {Nat.is_eq(q, l) == z : Bool}, +hq: Li.Le(1n+q, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), +nw: N.Board.quiet(ds, two, r, e, l), h: N.Board.quiet(bs, two, r, e, q)) -> N.Board.quiet(ds, two, r, e, q):
  match z:
    case True{}:
      %Equal.sym(Nat, q, l, K.eq.nat(q, l, ez)) : N.Board.quiet(ds, two, r, e, _)
      nw
    case False{}:
      board.other(bs, ds, two, l, r, e, q, hq, ez, s, st, h)

# the boards of k lanes, when that of the lane l is quiet
def boards(k: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +e: U32, +hk: Li.Le(k, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), +nw: N.Board.quiet(ds, two, r, e, l), h: N.Boards.quiet(k, bs, two, r, e)) -> N.Boards.quiet(k, ds, two, r, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+x, more}:
      (board.if(Nat.is_eq(p, l), bs, ds, two, l, r, e, p, {==}, hk, s, st, nw, x), boards(p, bs, ds, two, l, r, e, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), s, st, nw, more))

# The words of the first lane
# ---------------------------

def not.first(l: Nat, h: Li.Le(1n, l)) -> {Nat.is_eq(0n, l) == False{} : Bool}:
  match l h:
    case 0n h:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+_ _:
      {==}

def link(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +l1: Li.Le(1n, l), +hi: Li.Le(1n+i, 128n), +s: Af.Slices.kept(64n, l, two, bs, ds), h: S.Link.is(bs, two, Gr.U(i), x)) -> S.Link.is(ds, two, Gr.U(i), x):
  Sw.first.link(ds, two, i, x, Equal.trans(Maybe<&2, U32>, Bt.Slot(ds, two, 0n, i), Bt.Slot(bs, two, 0n, i), Some{x}, Af.slot(0n, i, l, two, bs, ds, {==}, hi, not.first(l, l1), s), Sw.first.slot(bs, two, i, x, h)))

# a word that goes with a bank
def said(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +b: Bool, +c: Nat, +i: U32, +x: U32, +l1: Li.Le(1n, l), +s: Af.Slices.kept(64n, l, two, bs, ds), +er: {r == Me.Bit(b) : U32}, +e: {U32.add(i, Me.Bit(b)) == Gr.U(Nat.add(c, A.One(b))) : U32}, +hc: Li.Le(2n+c, 128n), h: S.Link.is(bs, two, U32.add(i, r), x)) -> S.Link.is(ds, two, U32.add(i, r), x):
  +q = Equal.trans(U32, U32.add(i, r), U32.add(i, Me.Bit(b)), Gr.U(Nat.add(c, A.One(b))), Equal.cong(U32, U32, y => U32.add(i, y), r, Me.Bit(b), er), e)
  %Equal.sym(U32, U32.add(i, r), Gr.U(Nat.add(c, A.One(b))), q) : S.Link.is(ds, two, _, x)
  link(bs, ds, two, l, Nat.add(c, A.One(b)), x, l1, Wd.bank.in(b, c, hc), s, (%q : S.Link.is(bs, two, _, x); h))

def firsts(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +b: Bool, +e: U32, +w: Nat, +l1: Li.Le(1n, l), +s: Af.Slices.kept(64n, l, two, bs, ds), +er: {r == Me.Bit(b) : U32}, h: N.Firsts(bs, two, r, e, w, 0, 0, 0, 0)) -> N.Firsts(ds, two, r, e, w, 0, 0, 0, 0):
  match h:
    case Tuple{+k1, Tuple{Inl{Tuple{+m, Tuple{+x, Tuple{+k2, +le}}}}, +k3}}:
      (said(bs, ds, two, l, r, b, 50n, G.At.epochs(), e, l1, s, er, Wd.at.epochs(b), {==}, k1), (Inl{(m, (x, (said(bs, ds, two, l, r, b, 82n, G.At.width(), x, l1, s, er, Sa.at.width(b), {==}, k2), le)))}, said(bs, ds, two, l, r, b, 52n, G.At.pieces(), 0, l1, s, er, Wd.at.pieces(b), {==}, k3)))
    case Tuple{+k1, Tuple{Inr{+k2}, +k3}}:
      (said(bs, ds, two, l, r, b, 50n, G.At.epochs(), e, l1, s, er, Wd.at.epochs(b), {==}, k1), (Inr{said(bs, ds, two, l, r, b, 82n, G.At.width(), Gr.U(w), l1, s, er, Sa.at.width(b), {==}, k2)}, said(bs, ds, two, l, r, b, 52n, G.At.pieces(), 0, l1, s, er, Wd.at.pieces(b), {==}, k3)))

def not.zero(l: Nat, h: Li.Le(1n, l)) -> {Nat.is_eq(l, 0n) == False{} : Bool}:
  match l h:
    case 0n h:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+_ _:
      {==}

# The banks
# ---------

def turned.own(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +z: U32, +f: Fi.Fine(bs, two, z), +lt: Li.Le(1n+l, 64n), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds)) -> Bn.Turned(True{}, bs, ds, two, l, 48n):
  +h0 = {Ln.slot(bs, two, l, Ln.Halves(two), 48n, Ls.Get(bs, two, l, 1n, 48), Ln.halves(two), Ls.link(bs, two, l, z, 48n, f, lt, {==})) : Bt.Slot.is(bs, two, l, 48n, Ls.Get(bs, two, l, 1n, 48))}
  +h1 = {Ln.slot(ds, two, l, Ln.Halves(two), 48n, U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), Ln.halves(two), V.find(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), 1n, Gr.U(48n), Ar.Num{U32.xor(Ls.Get(bs, two, l, 1n, 48), 1)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, {==})) : Bt.Slot.is(ds, two, l, 48n, U32.xor(Ls.Get(bs, two, l, 1n, 48), 1))}
  %Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, 48n), Some{Ls.Get(bs, two, l, 1n, 48)}, h0) : {Bt.Slot(ds, two, l, 48n) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), _) : Maybe<&2, U32>}
  h1

def turned.if(z: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +q: Nat, +ez: {Nat.is_eq(q, l) == z : Bool}, +hq: Li.Le(1n+q, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +nw: Bn.Turned(True{}, bs, ds, two, l, 48n)) -> Bn.Turned(z, bs, ds, two, q, 48n):
  match z:
    case True{}:
      %Equal.sym(Nat, q, l, K.eq.nat(q, l, ez)) : Bn.Turned(True{}, bs, ds, two, _, 48n)
      nw
    case False{}:
      Af.slot(q, 48n, l, two, bs, ds, hq, {==}, ez, s)

def turned(k: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +hk: Li.Le(k, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +nw: Bn.Turned(True{}, bs, ds, two, l, 48n)) -> Bs.Own.turned(k, bs, ds, two, l):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      (turned.if(Nat.is_eq(p, l), bs, ds, two, l, p, {==}, hk, s, nw), turned(p, bs, ds, two, l, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hk), s, nw))

# no lane but the first one turns the words of the classes
def classes(k: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +w: Nat, +l1: Li.Le(1n, l), +hk: Li.Le(k, 6n), +s: Af.Slices.kept(64n, l, two, bs, ds)) -> Bs.Classes.turned(k, bs, ds, two, l, w):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((%Equal.sym(Bool, Nat.is_eq(l, 0n), False{}, not.zero(l, l1)) : Bn.Turned(_ && Nat.is_le(w, Bn.Pow(p)), bs, ds, two, 0n, Nat.add(90n, p)); Af.slot(0n, Nat.add(90n, p), l, two, bs, ds, {==}, K.le.trans(p, 6n, 37n, K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), hk), {==}), not.first(l, l1), s)), classes(p, bs, ds, two, l, w, l1, K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), hk), s))

def banks.of(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +w: Nat, +sm: Sw.Small(two), +sz: {Wr.Size(ds, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, +l1: Li.Le(1n, l), +hw: Li.Le(1n+l, w), +s: Af.Slices.kept(64n, l, two, bs, ds), +nw: Bn.Turned(True{}, bs, ds, two, l, 48n), +h: N.Banks.now(bs, two, r, l, w), pw: Wi.Power(w)) -> N.Banks.now(ds, two, r, 1n+l, w):
  match pw:
    case Tuple{+c, Tuple{+hc, +ew}}:
      %Equal.sym(Nat, w, Bn.Pow(c), ew) : N.Banks.now(ds, two, r, 1n+l, _)
      Br.banks.step()(bs)(ds)(two)(c)(r)(l)(sm)(sz)(hc)(K.le.lt(l, Bn.Pow(c), (%ew : Li.Le(1n+l, _); hw)))((%ew : N.Banks.now(bs, two, r, l, _); h))((turned(64n, bs, ds, two, l, {==}, s, nw), classes(6n, bs, ds, two, l, Bn.Pow(c), l1, {==}, s)))
