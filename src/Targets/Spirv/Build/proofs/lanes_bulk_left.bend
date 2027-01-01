# The mark of Rt.scan and Rt.slide, from any place on the way
# ===========================================================
#
# A lane may make some rounds of Rt.scan or Rt.slide with the turns that move cells, and others with the plain code of the function. Bulk.fn.law of ./lanes_bulk_fn.bend speaks of the turns with the cells from the start of a call to the end. Left.law starts
# after any number of rounds, and says more: at each turn where no cell is half moved the lane is again at such a place, with fewer rounds to go (Heads), and the two numbers of what is left are small (Small).

import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/marked_turn.bend as Mt
import ../group.bend as Bg
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/slide_spec.bend as Sls
import ../../Link/proofs/turn_row.bend as Rw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk_fn.bend as Bf
import ./lanes_bulk_scan.bend as Bsc

# What is left of a call
# ----------------------

def Lo(+gs: Ss.Ws()) -> Nat:
  Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from()))

def Hi(+gs: Ss.Ws()) -> Nat:
  Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to()))

def Tp(+gs: Ss.Ws()) -> Nat:
  Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))

def Words(+pg: Nat) -> Nat:
  Nat.mul(pg, Nt.Page.words())

# a scan at x, with the end of the old space at t, comes to p in k steps. The memory has end words
def Scan.way(+k: Nat, +m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat, +p: Ps.Pass) -> Data:
  Gc.And(Gc.And(Gc.And(Li.Le(2n, lo), Li.Le(lo, hi)), Gc.And(Li.Le(hi, x), Li.Le(x, t))), Gc.And(Gc.And(Li.Le(k, Bm.Many(end)), Li.Le(Bm.Pass.top(p), end)), Rw.Ends(k, Ps.Pass{m, t, x, False{}}, lo, hi, end, p)))

# a slide from i to j has k words to go
def Slide.way(+k: Nat, +m: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +t: Nat, +end: Nat) -> Data:
  Gc.And(Gc.And(Gc.And(Li.Le(2n, j), Li.Le(j, i)), Gc.And({Nat.add(k, i) == t : Nat}, Li.Le(t, end))), Gc.And(Gc.And(Li.Le(1n, to), Gc.And(Li.Le(Nat.sub(i, j), to), Li.Le(to, t))), Sls.Asks(k, m, i)))

# k rounds of Rt.scan with the words us in the state s come to e. The pages do not matter: the host may give more on the way
def Scan.left(+k: Nat, +us: Ss.Ws(), s: Nt.State, +e: Bm.Entry) -> Data:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      Hp.Ex(Nat, x => Hp.Ex(Ps.Pass, p => Hp.Ex(Nat, pe => Gc.And(Gc.And({us == [Nt.Wd.adr{x}] : Ss.Ws()}, {e == Bm.Scan.done(p, Nt.State{m, gs, pe, max, oks}) : Bm.Entry}), Scan.way(k, m, Lo(gs), Hi(gs), x, Tp(gs), Words(pg), p)))))

def Slide.left(+k: Nat, +us: Ss.Ws(), s: Nt.State, +e: Bm.Entry) -> Data:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      Hp.Ex(Nat, i => Hp.Ex(Nat, j => Hp.Ex(Nat, pe => Gc.And(Gc.And({us == [Nt.Wd.adr{i}, Nt.Wd.adr{j}] : Ss.Ws()}, {e == Bm.Entry{[Nt.Wd.adr{Nat.add(k, i)}, Nt.Wd.adr{Nat.add(k, j)}], Nt.State{Bm.Down(k, Nat.sub(i, j), Hi(gs), Tp(gs), m, i, j), gs, pe, max, oks}} : Bm.Entry}), Slide.way(k, m, i, j, Hi(gs), Tp(gs), Words(pg))))))

# of the function f of the runtime
def Left(f: Nt.Fn, +k: Nat, +us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry) -> Data:
  match f:
    case Nt.Fn.rt{+u}:
      Bool.pick(Data, Nat.is_eq(u, 11n), Scan.left(k, us, s, e), Bool.pick(Data, Nat.is_eq(u, 12n), Slide.left(k, us, s, e), Empty))
    case Nt.Fn.def{_, _, _}:
      Empty

# The law
# -------

# the link's state at a place with k rounds to go
def Head(+f: Nt.Fn, +k: Nat, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat, +e: Bm.Entry, +v: Mm.Buffers) -> Data:
  Hp.Ex(Ss.Ws(), us => Hp.Ex(Ss.Ws(), m => Hp.Ex(Ss.Ws(), gs => Hp.Ex(Nat, pg2 => Hp.Ex(Nat, max => Gc.And(Li.Le(pg, pg2), Gc.And(Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg2, max, us, cs, bank, v, most), Left(f, k, us, Nt.State{m, gs, pg2, max, Nil{}}, e))))))))

# where no cell is half moved, the lane is at such a place
def Heads(M: Bf.Mids(), +f: Nt.Fn, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat, +e: Bm.Entry) -> Type:
  @+k: Nat -> @+i: Nat -> @+v: Mm.Buffers -> @at: M(k)(i)(v) -> @none: N.Scan.none(v, Nat.double(top)) -> Head(f, k, n, top, cs, bank, most, pg, e, v)

# no more rounds than K, and a number of words that are still to copy
def Small(M: Bf.Mids(), +K: Nat) -> Type:
  @+k: Nat -> @+i: Nat -> @+v: Mm.Buffers -> @at: M(k)(i)(v) -> Gc.And(Li.Le(k, K), {Nm.fits(Nms.n29(), i) == True{} : Bool})

def Left.law(+f: Nt.Fn) -> Type:
  @+n: Lr.Nums -> @+top: Nat -> @+cs: List<&2, Fr.Saved> -> @+bank: Bool -> @+most: U32 -> @+pc: U32 -> @+acc: U32 -> @+us: List<&2, Nt.Wd> -> @+m: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+e: Bm.Entry -> @+v: Mm.Buffers -> @+k: Nat ->
    @t1: Li.Le(1n, top) -> @deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()) -> @mark: Mt.Marked(v, pc, Bg.Bulk.number(f)) -> @slice: Bsc.Held(top, v) -> @none: N.Scan.none(v, Nat.double(top)) -> @calm: S.Control.is(v, 0, 0) ->
    @state: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most) -> @left: Left(f, k, us, Nt.State{m, gs, pg, max, Nil{}}, e) ->
      Sigma<&1, &1, Bf.Mids(), M => Sigma<&1, &1, Nat, +i => M(k)(i)(v) & Bf.Goes(M, top, Bf.Cpu(pc, top, cs, bank, acc)) & Bf.Turns(M, f, us, Nt.State{m, gs, pg, max, Nil{}}, n, top, pc, cs, bank, acc, most, pg, e) & Bf.Hosts(M, n, top, cs, bank, most, pg) & Heads(M, f, n, top, cs, bank, most, pg, e) & Small(M, k)>>
