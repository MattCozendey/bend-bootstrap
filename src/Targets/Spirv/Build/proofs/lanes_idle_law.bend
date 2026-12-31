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
import ./lanes_idle_mid.bend as Mi
import ./lanes_boots.bend as Bo2
import ./lanes_main.bend as M
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Up
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/banks_steps_text.bend as Bs
import ./lanes_boards.bend as Bo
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

# A lane without work keeps the state between two calls
# =====================================================
#
# Idle.law of ./lanes_boots_turn.bend: the lane 1 + l has its turn in a dispatch in which the call did not come. It takes part, it has nothing to do, and Mid of ./lanes_boots.bend holds after it.

def Xs() -> Data:
  List<&2, U32>

# Numbers
# -------

def less(+w: Nat, +l: Nat, +h: Li.Le(1n+l, w)) -> Li.Le(l, w):
  K.le.trans(l, 1n+l, w, K.le.succ(l, l, K.le.refl(l)), h)

def not.not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# r is the bit of whether it is 1, also by two turns
def bit.back(+r: U32, +h: S.Yes(U32.is_lt(r, 2))) -> {r == Me.Bit(Bool.not(Bool.not(U32.is_eq(r, 1)))) : U32}:
  %Equal.sym(Bool, Bool.not(Bool.not(U32.is_eq(r, 1))), U32.is_eq(r, 1), not.not(U32.is_eq(r, 1))) : {r == Me.Bit(_) : U32}
  Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, h))

# Which lane it is
# ----------------

def pick.if(c: Bool, +p: Nat, +l: Nat, +two: Nat, +e: U32, +bs: Mm.Buffers, +ec: {Nat.is_eq(l, p) == c : Bool}, a: Mi.Lane(bs, two, e, 1n+p), h: Li.Le(1n+l, 1n+p), next: Li.Le(1n+l, p) -> Mi.Lane(bs, two, e, 1n+l)) -> Mi.Lane(bs, two, e, 1n+l):
  match c:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, ec)) : Mi.Lane(bs, two, e, 1n+_)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), ec)))

def pick(k: Nat, +l: Nat, +two: Nat, +e: U32, +bs: Mm.Buffers, a: Ac.Quiet(k, two, e, bs), h: Li.Le(1n+l, k)) -> Mi.Lane(bs, two, e, 1n+l):
  match k a:
    case 0n _:
      K.ff(Mi.Lane(bs, two, e, 1n+l), h)
    case 1n+(+p) Tuple{+x, +more}:
      pick.if(Nat.is_eq(l, p), p, l, two, e, bs, {==}, x, h, g => pick(p, l, two, e, bs, more, g))

# what the lane needs of its own words
def Own(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32) -> Data:
  Gc.And(Rd.Rests(bs, two, l, e), S.Yes(U32.is_lt(Ls.Get(bs, two, l, 1n, 86), U32.inc(e))))


def made(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +e: U32, h: Ac.Made(v, two, e)) -> S.Yes(U32.is_lt(Ls.Get(bs, two, l, 1n, 86), U32.inc(e))):
  match h:
    case Tuple{+x, Tuple{+k, +le}}:
      %Equal.sym(U32, Ls.Get(bs, two, l, 1n, 86), x, Sa.link(bs, two, l, v, f, vw, 86n, x, k)) : S.Yes(U32.is_lt(_, U32.inc(e)))
      le

def own.of(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +e: U32, +hr: N.Status.right(v), h: Ac.Ages(v, two, e)) -> Own(bs, two, l, e):
  match h:
    case Inl{Tuple{+old, +m}}:
      (Sa.rests(bs, two, l, v, f, vw, e, hr, Inl{(old, m)}), made(bs, two, l, v, f, vw, e, m))
    case Inr{Tuple{+k, Tuple{+f0, Tuple{+a, Tuple{+b, +m}}}}}:
      (Sa.rests(bs, two, l, v, f, vw, e, hr, Inr{(k, (f0, (a, (b, m))))}), made(bs, two, l, v, f, vw, e, m))

def own(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), h: Mi.Lane(bs, two, e, l)) -> Own(bs, two, l, e):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, +hr}, +a}}:
      own.of(bs, two, l, v, f, vw, e, hr, a)

# it has a view after its run too
def view(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +sm: Sw.Small(two), +sz: {Wr.Size(ds, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, h: Mi.Lane(bs, two, e, l)) -> Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, l, two, u)>:
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, _}}:
      Sw.view.move(l, two, v, bs, ds, sm, vw, sz)

def not.less(l: Nat, w: Nat, h: {Nat.is_lt(l, w) == False{} : Bool}) -> Li.Le(w, l):
  match l w h:
    case +a 0n _:
      K.le.of_zero(a)
    case 0n 1n+(+c) h:
      K.ft(Li.Le(1n+c, 0n), h)
    case 1n+(+a) 1n+(+c) h:
      not.less(a, c, h)

# The boards of lanes before it
# -----------------------------

def boards.below(k: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +e: U32, +hk: Li.Le(k, 64n), +hl: Li.Le(k, l), +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), h: N.Boards.quiet(k, bs, two, r, e)) -> N.Boards.quiet(k, ds, two, r, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+x, more}:
      (Mi.board.other(bs, ds, two, l, r, e, p, hk, Ap.less.ne(Nat.is_eq(p, l), p, l, {==}, hl), s, st, x), boards.below(p, bs, ds, two, l, r, e, less(64n, p, hk), less(l, p, hl), s, st, more))

# the boards of the last dispatch, whose lanes may be fewer
def boards.last(c: Bool, +w0: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +br: U32, +fg: U32, +sm: Sw.Small(two), +al: V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), +hw0: Li.Le(w0, 64n), +s: Af.Slices.kept(64n, l, two, bs, ds), +st: Oc.Stay(bs, ds), +vu: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, l, two, u)>, +ec: {Nat.is_lt(l, w0) == c : Bool}, +h: N.Boards.quiet(w0, bs, two, Me.Bit(b), e)) -> N.Boards.quiet(w0, ds, two, Me.Bit(b), e):
  match c:
    case True{}:
      Mi.boards(w0, bs, ds, two, l, Me.Bit(b), e, hw0, s, st, Mi.board.old(bs, ds, two, l, b, e, br, fg, sm, al, Sa.quiet.at(w0, l, bs, two, Me.Bit(b), e, h, K.lt.le(l, w0, ec)), vu), h)
    case False{}:
      boards.below(w0, bs, ds, two, l, Me.Bit(b), e, hw0, not.less(l, w0, ec), s, st, h)

# The buffers of the dispatch
# ---------------------------

def whole(+bs: Mm.Buffers, +ds: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(ds, b) == Mm.Buffers.at(bs, b) : Maybe<&2, Mm.Buffer>}, h: M.Whole(bs, b)) -> M.Whole(ds, b):
  match h:
    case Tuple{+n, Tuple{+s, +p}}:
      (n, (Equal.trans(Maybe<&2, U32>, Wr.Size(ds, b), Wr.Size(bs, b), Some{n}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Wr.Size.of(m), Mm.Buffers.at(ds, b), Mm.Buffers.at(bs, b), e), s), p))

# a word of the machine of the first lane
def control(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +l1: Li.Le(1n, l), +hi: Li.Le(1n+i, 128n), +s: Af.Slices.kept(64n, l, two, bs, ds), h: {Me.Read(bs, 0, Gr.U(i)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(ds, 0, Gr.U(i)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(i)), Me.Read(bs, 0, Gr.U(i)), Some{x}, Af.words.at(Sl.Slice.size(two), i, 0n, bs, ds, Af.slice.at(64n, 0n, l, two, bs, ds, Mi.not.first(l, l1), s, {==}), Ck.in.slice(two, i, hi)), h)

def fits(d: M.Disp, +two: Nat, +w: Nat, +l: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +l1: Li.Le(1n, l), +s: Af.Slices.kept(64n, l, two, bs, ds), +sz: {Wr.Size(ds, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, st: Oc.Stay(bs, ds), h: M.Fits(d, two, w, bs)) -> M.Fits(d, two, w, ds):
  match d st h:
    case M.Disp{+n, +size, +k} Tuple{+s1, Tuple{+s2, +s3}} Tuple{+e, Tuple{+p, Tuple{Tuple{+z, +fz}, Tuple{+room, Tuple{+code, Tuple{Tuple{+t, Tuple{+ht, +hp}}, Tuple{+w1, +w2}}}}}}}:
      (e, (p, ((Equal.trans(Maybe<&2, U32>, Wr.Size(ds, 0), Wr.Size(bs, 0), Some{size}, sz, z), fz), (room, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Al.word(bs, ds, 3, 4, s3), code),
        ((t, (control(bs, ds, two, l, 2n, t, l1, {==}, s, ht), hp)), (whole(bs, ds, 1, s1, w1), whole(bs, ds, 2, s2, w2))))))))

# the first lane sees what it saw
def root(+k: Nat, +h: Bo2.Driver, +g: N.Prog, +s0: Fl.Step, +e: U32, +o: Bo2.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +ds: Mm.Buffers, +l: Nat, +l1: Li.Le(1n, l), +s: Af.Slices.kept(64n, l, N.Prog.two(g), bs, ds), +st: Oc.Stay(bs, ds), a: Bo2.Root(False{}, k, h, g, s0, e, o, xs, bs)) -> Bo2.Root(False{}, k, h, g, s0, e, o, xs, ds):
  match a:
    case (+v, (+c, ((+vw, +more), now))):
      (v, (c, ((Af.view(0n, l, N.Prog.two(g), v, bs, ds, {==}, Mi.not.first(l, l1), s, st, vw), more), now)))
