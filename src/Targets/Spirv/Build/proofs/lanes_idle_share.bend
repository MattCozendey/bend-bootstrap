# WHAT A LANE WITHOUT WORK TOUCHES, FROM THE STATE
# ================================================
#
# In a dispatch in which the call did not come, each lane but the first one touches only what the deal gives it.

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
import ./lanes_idle_law.bend as Ig
import ./lanes_boots.bend as Bo2
import ./lanes_main.bend as M
import ../../Machine/proofs/together.bend as T2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss2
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
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as Ct1
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/like_same.bend as Lk
import ../../Machine/proofs/width_touched.bend as Wit
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/dispatch.bend as Dl
import ../../Machine/proofs/idle_passes.bend as Ie2
import ./lanes_boots_deal.bend as Bd
import ./lanes_stay_deal.bend as Sd
import ./lanes_stay_one.bend as So
import ./lanes_idle_touched.bend as It
import ./lanes_idle_quiet.bend as Qi

def Xs() -> Data:
  List<&2, U32>

# The deal
# --------

def Deals(+t: N.Turn, +bs: Mm.Buffers, +m: Nat) -> D.Deals():
  Bd.Deal(M.Turn.two(t), Sd.Bank(t), Gr.U(M.Turn.w(t)), Sd.Code(bs), Sd.Arrays(bs), m)

# the program has the word 4, so it has five words
def five.of(+bs: Mm.Buffers, h: Sigma<&2, &2, U32, n => K.P2({W.Size(bs, 3) == Some{n} : Maybe<&2, U32>}, S.Yes(U32.is_lt(4, 1073741824) && U32.is_lt(4, n)))>) -> Gc.Le(5n, Sd.Code(bs)):
  match h:
    case Tuple{+n, Tuple{+e, +l}}:
      %Equal.sym(Maybe<&2, U32>, W.Size(bs, 3), Some{n}, e) : Gc.Le(5n, U32.to_nat(Maybe.default(&2, U32, _, 0)))
      Dl.less.nat(4, n, l)

def five(+bs: Mm.Buffers, +y: U32, +h: {Me.Read(bs, 3, 4) == Some{y} : Maybe<&2, U32>}) -> Gc.Le(5n, Sd.Code(bs)):
  five.of(bs, K.p2.snd({Lk.Raw.of(Mm.Buffers.at(bs, 3), 4) == Some{y} : Maybe<&2, U32>}, Sigma<&2, &2, U32, n => K.P2({W.Size(bs, 3) == Some{n} : Maybe<&2, U32>}, S.Yes(U32.is_lt(4, 1073741824) && U32.is_lt(4, n)))>, Lk.read.some(Mm.Buffers.at(bs, 3), 4, y, h)))

def code.two(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{code, _}}}}}:
      code

def has(+t: N.Turn, +d: M.Disp, +l: Nat, +bs: Mm.Buffers, +m: Nat, +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs)) -> Wit.Has(D.Zones(l, Deals(t, bs, m))):
  Sd.size4(t, Sd.Code(bs), Sd.Arrays(bs), Bd.Mem(m), l, five(bs, Gr.U(M.Turn.two(t)), code.two(d, M.Turn.two(t), M.Turn.w(t), bs, f)))

# The lanes that take part
# ------------------------

def Rest(+code: Nat, +arr: Nat, +m: Nat) -> D.Deals():
  Con{D.Deal{3, 0n, code, 0n}, Con{D.Deal{2, 0n, arr, 1n}, Cu.Dealt(Dd.Mem(Bd.Mem(m)))}}

def starts(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +m: Nat, +ha: Wit.Has(Ie2.Zs(two, l, b, Gr.U(Wt.Wide(n)), Rest(Sd.Code(bs), Sd.Arrays(bs), m))), +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +hl: Li.Le(2n+l, w), +hw0: Li.Le(w0, 64n), +ew: {w == Wt.Wide(n) : Nat}, +hn: Li.Le(w, n), +fi: Rd.Fit(bs, two, size), +ow: Rd.Rests(bs, two, 1n+l, e), +bk: Bn.Bank.of(bs, two, b, 1n+l), +ys: Xs(), +u: Nat, +u64: Li.Le(u, 64n), +hs: Lo2.Asleep(ys, bs, two, 1n+l, b, e, u, Wt.Wide(n), size), x: Sigma<&2, &2, U32, t => {Me.Read(bs, 0, 2) == Some{t} : Maybe<&2, U32>}>) -> It.Within(kk, n, size, two, l, b, Rest(Sd.Code(bs), Sd.Arrays(bs), m), bs):
  match x:
    case Tuple{+t, +ht}:
      It.lane(kk, n, size, two, l, u, ys, b, e, t, bs, Rest(Sd.Code(bs), Sd.Arrays(bs), m), ha, Ig.host(two, w, n, size, kk, bs, fw), (%ew : Li.Le(2n+l, _); hl), K.le.trans(2n+l, w, n, hl, hn), ht, hs, u64)

def boards(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +m: Nat, +ha: Wit.Has(Ie2.Zs(two, l, b, Gr.U(Wt.Wide(n)), Rest(Sd.Code(bs), Sd.Arrays(bs), m))), +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +hl: Li.Le(2n+l, w), +hw0: Li.Le(w0, 64n), +ew: {w == Wt.Wide(n) : Nat}, +hn: Li.Le(w, n), +fi: Rd.Fit(bs, two, size), +ow: Rd.Rests(bs, two, 1n+l, e), +bk: Bn.Bank.of(bs, two, b, 1n+l), +u: Nat, +le: Li.Le(u, w0), +to: Rd.Told(bs, two, b, e, u), y: Sa.Listed(Nat.min(u, Wt.Wide(n)), 0n, bs, two, b, e)) -> It.Within(kk, n, size, two, l, b, Rest(Sd.Code(bs), Sd.Arrays(bs), m), bs):
  match y:
    case Tuple{+ys, Tuple{+len, Tuple{+ca, +sh}}}:
      starts(two, w, n, size, kk, l, w0, b, e, bs, m, ha, fw, hl, hw0, ew, hn, fi, ow, bk, ys, u, K.le.trans(u, w0, 64n, le, hw0), (fi, (Lo2.host.two(n, size, two, bs, Ig.host(two, w, n, size, kk, bs, fw)), (bk, (to, ((len, (ca, sh)), ow))))), Ig.turns(two, w, n, size, kk, bs, fw))

def runs(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +m: Nat, +ha: Wit.Has(Ie2.Zs(two, l, b, Gr.U(Wt.Wide(n)), Rest(Sd.Code(bs), Sd.Arrays(bs), m))), +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +hl: Li.Le(2n+l, w), +hw0: Li.Le(w0, 64n), +ew: {w == Wt.Wide(n) : Nat}, +hn: Li.Le(w, n), +fi: Rd.Fit(bs, two, size), +ow: Rd.Rests(bs, two, 1n+l, e), +bk: Bn.Bank.of(bs, two, b, 1n+l), x: Sa.Told(bs, two, b, e, w0), y: @+u: Nat -> Li.Le(u, w0) -> Sa.Listed(Nat.min(u, Wt.Wide(n)), 0n, bs, two, b, e)) -> It.Within(kk, n, size, two, l, b, Rest(Sd.Code(bs), Sd.Arrays(bs), m), bs):
  match x:
    case Tuple{+u, Tuple{+le, +to}}:
      boards(two, w, n, size, kk, l, w0, b, e, bs, m, ha, fw, hl, hw0, ew, hn, fi, ow, bk, u, le, to, y(u)(le))

def taking(+g: N.Prog, +q: Ss2.Fix, +s0: Fl.Step, +r: U32, +e: U32, +w0: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +bs: Mm.Buffers, +m: Nat, +ha: Wit.Has(Ie2.Zs(N.Prog.two(g), l, U32.is_eq(r, 1), Gr.U(w), Rest(Sd.Code(bs), Sd.Arrays(bs), m))), +fw: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), w, bs), +hl: Li.Le(2n+l, w), +w1: Li.Le(1n, w0), a: Gc.And(Bo2.Others(N.Turn{g, q, s0, r, e, w0}, g, r, e, w0, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w0, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, w0, w0)))) -> It.Within(kk, n, size, N.Prog.two(g), l, U32.is_eq(r, 1), Rest(Sd.Code(bs), Sd.Arrays(bs), m), bs):
  match a:
    case Tuple{Tuple{Tuple{+f30, +hw0}, Tuple{+la, +bq}}, Tuple{+f0, Tuple{+hr, +more}}}:
      +two = N.Prog.two(g)
      +b = U32.is_eq(r, 1)
      +wi = Ig.wide.is(two, w, n, size, kk, bs, fw)
      +ew = K.p2.fst({w == Wt.Wide(n) : Nat}, Li.Le(w, n), wi)
      +fi = Ig.fit.of(two, w, n, size, kk, bs, f30, fw)
      +f = Ln.fits(two, Rd.fit.small(bs, two, size, fi))
      +lt = K.le.trans(2n+l, w, 64n, hl, Ig.wide.in(n, w, ew))
      +er = Equal.sym(U32, Me.Bit(b), r, Br.bit.of(r, hr))
      +ow = Ig.own(N.Prog.nums(g), bs, two, 1n+l, e, f, Ig.pick(63n, N.Prog.nums(g), l, two, e, bs, Ac.quiet.of(63n, N.Turn{g, q, s0, r, e, w0}, g, e, w0, bs, la), lt))
      +hb = {(%ew : Wit.Has(Ie2.Zs(two, l, b, Gr.U(_), Rest(Sd.Code(bs), Sd.Arrays(bs), m))); ha) : Wit.Has(Ie2.Zs(two, l, b, Gr.U(Wt.Wide(n)), Rest(Sd.Code(bs), Sd.Arrays(bs), m)))}
      runs(two, w, n, size, kk, l, w0, b, e, bs, m, hb, fw, hl, hw0, ew, K.p2.snd({w == Wt.Wide(n) : Nat}, Li.Le(w, n), wi), fi, Ig.own.rests(bs, two, 1n+l, e, ow), Qi.bank(bs, two, 1n+l, r, w0, f, w1, K.le.of_zero(l), lt, (hr, more)),
        Sa.told(bs, two, r, b, e, w0, er, f0),
        +u => le => Sa.listed(Nat.min(u, Wt.Wide(n)), 0n, w0, bs, two, b, e, f, (%er : N.Boards.quiet(w0, bs, two, _, e); bq),
          (%Equal.sym(Nat, Nat.add(Nat.min(u, Wt.Wide(n)), 0n), Nat.min(u, Wt.Wide(n)), K.add.zero(Nat.min(u, Wt.Wide(n)))) : Li.Le(_, w0); K.le.trans(Nat.min(u, Wt.Wide(n)), u, w0, Mx.min.l(u, Wt.Wide(n)), le))))


# the words of the deal say the lanes of the dispatch as the turn, the shader as the run
def wide.turn(+n: Nat, +w: Nat, +size: U32, +kk: Nat, +two: Nat, +l: Nat, +b: Bool, +es: D.Deals(), +bs: Mm.Buffers, +e: {w == Wt.Wide(n) : Nat}, h: It.Within(kk, n, size, two, l, b, es, bs)) -> Zo.Inside(So.Touched(M.Disp{n, size, kk}, 1n+l, bs), Ie2.Zs(two, l, b, Gr.U(w), es)):
  %Equal.sym(Nat, w, Wt.Wide(n), e) : Zo.Inside(So.Touched(M.Disp{n, size, kk}, 1n+l, bs), Ie2.Zs(two, l, b, Gr.U(_), es))
  h

def share.if(z: Bool, t: N.Turn, d: M.Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +m: Nat, +hl: Gc.Le(2n+l, M.Disp.n(d)), +w1: Gc.Le(1n, w0), +fw: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), +ha: Wit.Has(D.Zones(1n+l, Deals(t, bs, m))), +ez: {Nat.is_lt(1n+l, M.Turn.w(t)) == z : Bool}, a: Qi.Around(M.Turn.last(t, w0), bs)) -> Zo.Inside(So.Touched(d, 1n+l, bs), D.Zones(1n+l, Deals(t, bs, m))):
  match z t d a:
    case True{} N.Turn{+g, +q, +s0, +r, +e, +w} M.Disp{+n, +size, +kk} a:
      wide.turn(n, w, size, kk, N.Prog.two(g), l, U32.is_eq(N.Other(r), 1), Rest(Sd.Code(bs), Sd.Arrays(bs), m), bs, K.p2.fst({w == Wt.Wide(n) : Nat}, Li.Le(w, n), Ig.wide.is(N.Prog.two(g), w, n, size, kk, bs, fw)), taking(g, q, s0, N.Other(r), e, w0, w, n, size, kk, l, bs, m, ha, fw, K.lt.le(1n+l, w, ez), w1, a))
    case False{} +t2 +d2 _:
      Sd.out.at(M.Turn.two(t2), M.Turn.w(t2), d2, 1n+l, bs, D.Zones(1n+l, Deals(t2, bs, m)), ha, Ig.not.less(1n+l, M.Turn.w(t2), ez), hl, fw)

# LAW
def share(+t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +m: Nat, +hl: Gc.Le(2n+l, M.Disp.n(d)), +w1: Gc.Le(1n, w0), +fw: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), a: Qi.Around(M.Turn.last(t, w0), bs)) -> Zo.Inside(So.Touched(d, 1n+l, bs), D.Zones(1n+l, Deals(t, bs, m))):
  share.if(Nat.is_lt(1n+l, M.Turn.w(t)), t, d, l, w0, bs, m, hl, w1, fw, has(t, d, 1n+l, bs, m, fw), {==}, a)
