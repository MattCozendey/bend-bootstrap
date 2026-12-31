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

# A lane that has no work comes to its end also when it is alone
# ==============================================================
#
# Quiet.law of ./lanes_boots_turn.bend: each lane but the first one, with the buffers that the host starts the dispatch with. It is the run of ./lanes_idle_after.bend, with the bank that all lanes read then.

def Xs() -> Data:
  List<&2, U32>

# The bank
# --------

def either(a: Nat, b: Nat) -> {Nat.is_lt(a, b) || Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      either(p, q)

# after a whole dispatch each lane reads the bank that it wrote
def next.all(+r: U32, +w: Nat, +l: Nat, +w1: Li.Le(1n, w)) -> {N.Bank.next(r, w, w, l) == r : U32}:
  %Equal.sym(Bool, Nat.is_le(1n, w), True{}, w1) : {Bool.pick(U32, _ && (Nat.is_lt(l, w) || Nat.is_le(w, l)), r, N.Other(r)) == r : U32}
  %Equal.sym(Bool, Nat.is_lt(l, w) || Nat.is_le(w, l), True{}, either(l, w)) : {Bool.pick(U32, _, r, N.Other(r)) == r : U32}
  {==}

def bank(+bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +w: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +w1: Li.Le(1n, w), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), h: N.Banks.now(bs, two, r, w, w)) -> Bn.Bank.of(bs, two, U32.is_eq(r, 1), l):
  match h:
    case Tuple{+hr, Tuple{_, +more}}:
      Br.bank.slot(bs, two, U32.is_eq(r, 1), l, f, (%Equal.trans(U32, N.Bank.next(r, w, w, l), r, Me.Bit(U32.is_eq(r, 1)), next.all(r, w, l, w1), Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr))) : S.Bank.of(bs, two, _, l); Sa.bank.at(63n, l, bs, two, r, w, w, l1, more, lt)))

# The run
# -------


def some(m: Maybe<&2, Me.St>, +x: Me.St, h: {m == Some{x} : Maybe<&2, Me.St>}) -> S.Yes(Maybe.is_some(&2, Me.St, m)):
  match m:
    case None{}:
      K.none.some(Me.St, S.Yes(False{}), x, h)
    case Some{_}:
      {==}

def ends(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), x: Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, br => Sigma<&2, &2, U32, fg => Af.After(Pe.Shader(9n+Nat.sub(kk, 9n), Gr.U(1n+l), Wt.Vars(n, size), bs), two, 1n+l, b, e, bs, ds, br, fg)>>>) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(M.Disp{n, size, kk}, 1n+l, bs))):
  match x:
    case Tuple{+ds, Tuple{+br, Tuple{+fg, Tuple{_, Tuple{Tuple{+ws, +run}, _}}}}}:
      some(M.Run(M.Disp{n, size, kk}, 1n+l, bs), Me.St{ws, ds}, (%K.le.sub(9n, kk, Ig.passes(two, w, n, size, kk, bs, fw)) : {Pe.Shader(_, Gr.U(1n+l), Wt.Vars(n, size), bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}; run))

def starts(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +hl: Li.Le(2n+l, w), +hw0: Li.Le(w0, 64n), +ew: {w == Wt.Wide(n) : Nat}, +hn: Li.Le(w, n), +fi: Rd.Fit(bs, two, size), +ow: Rd.Rests(bs, two, 1n+l, e), +bk: Bn.Bank.of(bs, two, b, 1n+l), +ys: Xs(), +u: Nat, +u64: Li.Le(u, 64n), +hs: Lo2.Asleep(ys, bs, two, 1n+l, b, e, u, Wt.Wide(n), size), x: Sigma<&2, &2, U32, t => {Me.Read(bs, 0, 2) == Some{t} : Maybe<&2, U32>}>) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(M.Disp{n, size, kk}, 1n+l, bs))):
  match x:
    case Tuple{+t, +ht}:
      ends(two, w, n, size, kk, l, w0, b, e, bs, fw, Af.lane(Nat.sub(kk, 9n), n, size, two, 1n+l, u, ys, b, e, t, bs, Ig.host(two, w, n, size, kk, bs, fw), (%ew : Li.Le(2n+l, _); hl), K.le.trans(2n+l, w, n, hl, hn), ht, hs, u64, K.le.of_zero(l), K.le.trans(2n+l, w, 64n, hl, Ig.wide.in(n, w, ew))))

def boards(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +hl: Li.Le(2n+l, w), +hw0: Li.Le(w0, 64n), +ew: {w == Wt.Wide(n) : Nat}, +hn: Li.Le(w, n), +fi: Rd.Fit(bs, two, size), +ow: Rd.Rests(bs, two, 1n+l, e), +bk: Bn.Bank.of(bs, two, b, 1n+l), +u: Nat, +le: Li.Le(u, w0), +to: Rd.Told(bs, two, b, e, u), y: Sa.Listed(Nat.min(u, Wt.Wide(n)), 0n, bs, two, b, e)) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(M.Disp{n, size, kk}, 1n+l, bs))):
  match y:
    case Tuple{+ys, Tuple{+len, Tuple{+ca, +sh}}}:
      starts(two, w, n, size, kk, l, w0, b, e, bs, fw, hl, hw0, ew, hn, fi, ow, bk, ys, u, K.le.trans(u, w0, 64n, le, hw0), (fi, (Lo2.host.two(n, size, two, bs, Ig.host(two, w, n, size, kk, bs, fw)), (bk, (to, ((len, (ca, sh)), ow))))), Ig.turns(two, w, n, size, kk, bs, fw))

def runs(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +w0: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +hl: Li.Le(2n+l, w), +hw0: Li.Le(w0, 64n), +ew: {w == Wt.Wide(n) : Nat}, +hn: Li.Le(w, n), +fi: Rd.Fit(bs, two, size), +ow: Rd.Rests(bs, two, 1n+l, e), +bk: Bn.Bank.of(bs, two, b, 1n+l), x: Sa.Told(bs, two, b, e, w0), y: @+u: Nat -> Li.Le(u, w0) -> Sa.Listed(Nat.min(u, Wt.Wide(n)), 0n, bs, two, b, e)) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(M.Disp{n, size, kk}, 1n+l, bs))):
  match x:
    case Tuple{+u, Tuple{+le, +to}}:
      boards(two, w, n, size, kk, l, w0, b, e, bs, fw, hl, hw0, ew, hn, fi, ow, bk, u, le, to, y(u)(le))

# the state of a turn without the parts of the first lane
def Around(t: N.Turn, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s0, +r, +e, +w0}:
      Gc.And(Bo2.Others(N.Turn{g, q, s0, r, e, w0}, g, r, e, w0, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w0, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, w0, w0)))

# a lane that takes part. r: the bank that the last dispatch wrote
def taking(+g: N.Prog, +q: Ss2.Fix, +s0: Fl.Step, +r: U32, +e: U32, +w0: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +l: Nat, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), w, bs), +hl: Li.Le(2n+l, w), +w1: Li.Le(1n, w0), a: Gc.And(Bo2.Others(N.Turn{g, q, s0, r, e, w0}, g, r, e, w0, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w0, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, w0, w0)))) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(M.Disp{n, size, kk}, 1n+l, bs))):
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
      runs(two, w, n, size, kk, l, w0, b, e, bs, fw, hl, hw0, ew, K.p2.snd({w == Wt.Wide(n) : Nat}, Li.Le(w, n), wi), fi, K.p2.fst(Rd.Rests(bs, two, 1n+l, e), S.Yes(U32.is_lt(Ls.Get(bs, two, 1n+l, 1n, 86), U32.inc(e))), ow), bank(bs, two, 1n+l, r, w0, f, w1, K.le.of_zero(l), lt, (hr, more)),
        Sa.told(bs, two, r, b, e, w0, er, f0),
        +u => le => Sa.listed(Nat.min(u, Wt.Wide(n)), 0n, w0, bs, two, b, e, f, (%er : N.Boards.quiet(w0, bs, two, _, e); bq),
          (%Equal.sym(Nat, Nat.add(Nat.min(u, Wt.Wide(n)), 0n), Nat.min(u, Wt.Wide(n)), K.add.zero(Nat.min(u, Wt.Wide(n)))) : Li.Le(_, w0); K.le.trans(Nat.min(u, Wt.Wide(n)), u, w0, Mx.min.l(u, Wt.Wide(n)), le))))

def rested(+t: N.Turn, +d: M.Disp, +l: Nat, +bs: Mm.Buffers, x: Sigma<&2, &2, Me.St, x => K.P2({M.Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>}, {T2.St.buffers(x) == bs : Mm.Buffers})>) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(d, l, bs))):
  match x:
    case Tuple{+x, Tuple{+e, _}}:
      some(M.Run(d, l, bs), x, e)

def quiet.if(z: Bool, t: N.Turn, d: M.Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +hl: Gc.Le(2n+l, M.Disp.n(d)), +w1: Gc.Le(1n, w0), +fw: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), +ez: {Nat.is_lt(1n+l, M.Turn.w(t)) == z : Bool}, a: Around(M.Turn.last(t, w0), bs)) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(d, 1n+l, bs))):
  match z t d a:
    case True{} N.Turn{+g, +q, +s0, +r, +e, +w} M.Disp{+n, +size, +kk} a:
      taking(g, q, s0, N.Other(r), e, w0, w, n, size, kk, l, bs, fw, K.lt.le(1n+l, w, ez), w1, a)
    case False{} +t2 +d2 _:
      rested(t2, d2, 1n+l, bs, Br.rest()(t2)(d2)(1n+l)(bs)(Ig.not.less(1n+l, M.Turn.w(t2), ez))(hl)(fw))

# LAW
def quiet(+t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +hl: Gc.Le(2n+l, M.Disp.n(d)), +w1: Gc.Le(1n, w0), +fw: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), a: Around(M.Turn.last(t, w0), bs)) -> S.Yes(Maybe.is_some(&2, Me.St, M.Run(d, 1n+l, bs))):
  quiet.if(Nat.is_lt(1n+l, M.Turn.w(t)), t, d, l, w0, bs, hl, w1, fw, {==}, a)
