import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/lane_start.bend as Ls
import ../../Link/proofs/scan_spec.bend as Sp
import ../group.bend as Bg
import ./lanes_scans.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# The mark of Rt.scan and Rt.slide, for the link
# ==============================================
#
# A call of Rt.scan (11) or Rt.slide (12) comes to a mark. Its turns do to the machine what Bm.Fn.entry does to the words of the function and to the state; then the plain code of the function goes on from there. So the link takes the mark
# as one step on the state, for each code that the function may have, and needs to know nothing of the plain code behind it.
#
# Bulk.fn.law is one text for both functions. The rows of Rt.scan are proven from ./lanes_scan_state.bend, those of Rt.slide from ../../Link/proofs/slide_means.bend and ../../Machine/proofs/marked_slide.bend.

def Vs() -> Data:
  List<&2, U32>

# no place of ps has the half word o
def Off.all(ps: List<&2, Gc.Spot>, +o: U32) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Sp.Off(o, a, Nat.add(n, a)), Off.all(rest, o))

# the word o of control is not one of the n words of the frame at fp, not the end of the old space (Reg.top), and not one of the four words of the slice that a scan uses
def Off.control(+two: Nat, +fp: Nat, +n: Nat, +o: U32) -> Data:
  Gc.And(Sp.Off(o, fp, Nat.add(n, fp)), Gc.And({U32.is_eq(o, 24) == False{} : Bool}, Gc.Alt(Li.Le(1n+U32.to_nat(o), Nat.add(Sl.Slice.links(two), 96n)), Li.Le(Nat.add(Sl.Slice.links(two), 100n), U32.to_nat(o)))))

def Off.any(b: U32, +ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +o: U32) -> Data:
  match b:
    case 0:
      Off.control(two, fp, n, o)
    case 1:
      Off.all(ps, o)
    case _:
      Unit

# control and the memory have the size that they had
def Sizes(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({W.Size(w, 0) == W.Size(v, 0) : Maybe<&2, U32>}, {W.Size(w, 1) == W.Size(v, 1) : Maybe<&2, U32>})

# all other words stay
def Keeps(+ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+b: U32 -> @+o: U32 -> @out: Off.any(b, ps, two, fp, n, o) -> {Me.Read(w, b, o) == Me.Read(v, b, o) : Maybe<&2, U32>}

# the machine at the mark at pc, in the frame of a call with the callers cs
def Cpu(+pc: U32, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +acc: U32) -> S.Cpu:
  S.Cpu{pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc}

# the state of the link, when the memory has pg pages or more: the host may give more on the way
def State(+n: Lr.Nums, +top: Nat, +us: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat, s: Nt.State, +v: Mm.Buffers) -> Data:
  match s:
    case Nt.State{+m, +gs, _, +max, _}:
      Hp.Ex(Nat, pg2 => Gc.And(Gc.Le(pg, pg2), Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg2, max, us, cs, bank, v, most)))

# fewer turns are left: k counts steps, and i what is left of the one that is not done
def Less(+k: Nat, +i: Nat, +k2: Nat, +i2: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+k2, k), Gc.And(Gc.Le(k2, k), Gc.Le(1n+i2, i)))

# M(k, i, v): what holds between two turns of the mark
def Mids() -> Type:
  Nat -> Nat -> Mm.Buffers -> Data

# a turn leaves the lane at the mark, with less to do, or behind it, with the words and the state of the entry e
def After(M: Mids(), +n: Lr.Nums, +top: Nat, +pc: U32, +cs: List<&2, Fr.Saved>, +bank: Bool, +acc: U32, +most: U32, +pg: Nat, e: Bm.Entry, +k: Nat, +i: Nat, +d: S.Cpu, +w: Mm.Buffers) -> Data:
  match e:
    case Bm.Entry{+us, +s}:
      Gc.Alt(Gc.And({d == Cpu(pc, top, cs, bank, acc) : S.Cpu}, Hp.Ex(Nat, k2 => Hp.Ex(Nat, i2 => Gc.And(Less(k, i, k2, i2), M(k2)(i2)(w))))),
        Gc.And({d == Cpu(U32.add(pc, 4), top, cs, bank, acc) : S.Cpu}, Gc.And(S.Control.is(w, 0, 0), Gc.And(N.Scan.none(w, Nat.double(top)), State(n, top, us, cs, bank, most, pg, s, w)))))

# there is a turn
def Goes(M: Mids(), +top: Nat, +d: S.Cpu) -> Type:
  @+k: Nat -> @+i: Nat -> @+v: Mm.Buffers -> @+vs: Vs() -> @at: M(k)(i)(v) -> @from: Sc.From(vs, d) -> Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(N.Bulk(Nat.double(top), vs, v, ws, u), Hp.Ex(S.Cpu, d1 => S.Vars.cpu(ws, d1)))))

# and each turn does so
def Turns(M: Mids(), +f: Nt.Fn, +us: List<&2, Nt.Wd>, +s: Nt.State, +n: Lr.Nums, +top: Nat, +pc: U32, +cs: List<&2, Fr.Saved>, +bank: Bool, +acc: U32, +most: U32, +pg: Nat, +e: Bm.Entry) -> Type:
  @+k: Nat -> @+i: Nat -> @+v: Mm.Buffers -> @+vs: Vs() -> @+ws: Vs() -> @+u: Mm.Buffers -> @+d: S.Cpu -> @at: M(k)(i)(v) -> @from: Sc.From(vs, Cpu(pc, top, cs, bank, acc)) -> @turn: N.Bulk(Nat.double(top), vs, v, ws, u) -> @to: S.Vars.cpu(ws, d) ->
    After(M, n, top, pc, cs, bank, acc, most, pg, e, k, i, d, u) & Keeps(Bm.Fn.writes(f, us, s), Nat.double(top), Fr.Fp(Fr.Depth(cs), top, bank), List.length(&2, Nt.Wd, us), v, u) & Sizes(v, u)

# what the host does between two turns stops nothing, when it keeps the state of the link for any words of a function and any state
def Hosts(M: Mids(), +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat) -> Type:
  @+k: Nat -> @+i: Nat -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @at: M(k)(i)(v) -> @puts: N.Break.puts(v, w, Nat.double(top)) -> @more: Sc.Grown(v, w) ->
    @keep: (@+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> State(n, top, ws, cs, bank, most, pg, t, v) -> State(n, top, ws, cs, bank, most, pg, t, w)) -> M(k)(i)(w)

# THE LAW of the mark of f. us, s: the words and the state at the call; e: those that the mark leaves. A heap that is not right has no e
def Bulk.fn.law(+f: Nt.Fn) -> Type:
  @+n: Lr.Nums -> @+top: Nat -> @+cs: List<&2, Fr.Saved> -> @+bank: Bool -> @+most: U32 -> @+pc: U32 -> @+acc: U32 -> @+us: List<&2, Nt.Wd> -> @+m: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+e: Bm.Entry -> @+v: Mm.Buffers ->
    @t1: Li.Le(1n, top) -> @deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()) -> @wide: Li.Le(List.length(&2, Nt.Wd, us), top) ->
    @bulk: {U32.is_eq(Bg.Bulk.number(f), 0) == False{} : Bool} -> @mark: Mt.Marked(v, pc, Bg.Bulk.number(f)) -> @slice: Ls.Slice(top, v) -> @none: N.Scan.none(v, Nat.double(top)) -> @calm: S.Control.is(v, 0, 0) ->
    @state: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most) -> @right: {Bm.Fn.entry(f, us, Nt.State{m, gs, pg, max, Nil{}}) == Some{e} : Maybe<&2, Bm.Entry>} ->
      Sigma<&1, &1, Mids(), M => Sigma<&1, &1, Nat, +k => Sigma<&1, &1, Nat, +i => M(k)(i)(v) & Goes(M, top, Cpu(pc, top, cs, bank, acc)) & Turns(M, f, us, Nt.State{m, gs, pg, max, Nil{}}, n, top, pc, cs, bank, acc, most, pg, e) & Hosts(M, n, top, cs, bank, most, pg)>>>

def Scan.law() -> Type:
  Bulk.fn.law(Nt.Fn.rt{11n})

def Slide.law() -> Type:
  Bulk.fn.law(Nt.Fn.rt{12n})
