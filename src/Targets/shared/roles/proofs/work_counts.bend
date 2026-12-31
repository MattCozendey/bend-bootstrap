# roles: the numbers of a helper
# ==============================
#
# What Work.runs of state.bend does not say, and the code needs: how many calls are done, the turns, the words that the call
# made with the address where it starts to count, and the frame at the bottom of the memory. And what Worker.has reads of the low words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm

# The numbers
# -----------

def Len(ds: List<&2, Th.Call>) -> Nat:
  List.length(&2, Th.Call, ds)

# the frame at the bottom of the memory, which Rt.run writes at the start of each step
def Bottom(+m: T.Mem()) -> Data:
  {Hp.Mem.words(2n, m, Rt.Bottom.frame()) == Tb.Bottom.words() : T.Mem()}

# the calls of ds are done in this step, which has place for one more; and so many collections there were
def Steps(+ds: List<&2, Th.Call>, +m: T.Mem()) -> Data:
  Hp.Ex(Nat, j => Gc.And({Nt.Mem.get(m, 34n) == Nt.Wd.num{Len(ds)} : Nt.Wd}, Gc.And(Gc.Le(1n+Len(ds), Wo.Done.most()), Gc.And({Nt.Mem.get(m, 35n) == Nt.Wd.num{j} : Nt.Wd}, Gc.And(Mm.Small(j), Bottom(m))))))

# the call made k words up to the last collection, and those from the address e to Reg.hp
def Makes(+m: T.Mem(), +r: Gc.Regs) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(Nat, e => Gc.And(Gc.And({Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}, Mm.Small(k)), Gc.And({Nt.Mem.get(m, 39n) == Nt.Wd.adr{e} : Nt.Wd}, Gc.Le(e, Gc.Regs.hp(r))))))

# WHAT WORK.RUNS NEEDS TOO
def Work.counts(+ds: List<&2, Th.Call>, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, _, _, _}: Gc.And(Steps(ds, m), Makes(m, r))

# The bottom frame
# ----------------

def bottom.keep(+m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +n: T.Mem(), +new2: Ke.Spots(), +old2: Ke.Spots(), k: Ah.Keeps(m, new, old, n, new2, old2), b: Bottom(m)) -> Bottom(n):
  ((_, (_, (_, (_, e)))), _) = k
  Equal.trans(T.Mem(), Hp.Mem.words(2n, n, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), Tb.Bottom.words(), e, b)

def bottom.word(+m: T.Mem(), +b: Bottom(m), -i: Nat) -> {Nt.Mem.get(Hp.Mem.words(2n, m, Rt.Bottom.frame()), i) == Nt.Mem.get(Tb.Bottom.words(), i) : Nt.Wd}:
  Equal.cong(T.Mem(), Nt.Wd, ws => Nt.Mem.get(ws, i), Hp.Mem.words(2n, m, Rt.Bottom.frame()), Tb.Bottom.words(), b)

# FACT: it holds no frames
def bottom.holds(+m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +b: Bottom(m)) -> Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tu.Turn.frame()):
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +e0 = {bottom.word(m, b, 0n) : {Nt.Mem.get(m, 2n) == hdr : Nt.Wd}}
  +e1 = {bottom.word(m, b, 1n) : {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd}}
  Inl{Hk.cell.out(Nt.Cell.frame{}, False{}, Re.Pair.trees(Gc.Tree.leaf{hdr}, Gc.Tree.leaf{Nt.Wd.none{}}), m, new, old, Rt.Bottom.frame(), False{},
    ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, 2n), hdr, e0) : {Nt.Op.size.of(Nt.Cell.frame{}, _) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m, 2n)) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}), ({==},
      Inr{Inr{({==}, ({==}, ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m, 2n), hdr, e0), ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m, 3n), Nt.Wd.none{}, e1), ({==}, Unit{})))))))}})))}

# Other words
# -----------

# the word i is the same
def Same(+m: T.Mem(), +n: T.Mem(), +i: Nat) -> Data:
  {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}

def steps.keep(+ds: List<&2, Th.Call>, +m: T.Mem(), +n: T.Mem(), +e34: Same(m, n, 34n), +e35: Same(m, n, 35n), +b2: Bottom(n), h: Steps(ds, m)) -> Steps(ds, n):
  match h:
    case Tuple{+j, Tuple{d, Tuple{few, Tuple{t, Tuple{sm, _}}}}}:
      (j, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 34n), Nt.Mem.get(m, 34n), Nt.Wd.num{Len(ds)}, e34, d), (few, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 35n), Nt.Mem.get(m, 35n), Nt.Wd.num{j}, e35, t), (sm, b2)))))

def busy.keep(run: List<&2, Th.Call>, +m: T.Mem(), +n: T.Mem(), +e32: Same(m, n, 32n), +e33: Same(m, n, 33n), h: Th.Busy.has(run, m)) -> Th.Busy.has(run, n):
  match run h:
    case Nil{} h: Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Wd.num{0n}, e33, h)
    case Con{Th.Call{U32{+w}, +o}, Nil{}} Tuple{a, b}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Wd.num{1n}, e33, a), Equal.trans(Nt.Wd, Nt.Mem.get(n, 32n), Nt.Mem.get(m, 32n), Nt.Wd.u32{w}, e32, b))
    case Con{Th.Call{U32{+w}, +o}, Con{+c, +rest}} h: Empty.absurd(Th.Busy.has(Con{Th.Call{U32{w}, o}, Con{c, rest}}, n), h)

def last.keep(qs: Th.Nexts(), +m: T.Mem(), +n: T.Mem(), +e37: Same(m, n, 37n), h: Th.Last.has(qs, m)) -> Th.Last.has(qs, n):
  match qs h:
    case Nil{} _: Unit{}
    case Con{+q, +rest} h: Equal.trans(Nt.Wd, Nt.Mem.get(n, 37n), Nt.Mem.get(m, 37n), Nt.Wd.num{Th.Nexts.last(Con{q, rest}, 0n)}, e37, h)

# FACT: Worker.has reads these words
def has.keep(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: T.Mem(), +n: T.Mem(), +e32: Same(m, n, 32n), +e33: Same(m, n, 33n), +e36: Same(m, n, 36n), +e37: Same(m, n, 37n), h: Th.Worker.has(t, cs, run, ds, qs, ss, m)) -> Th.Worker.has(t, cs, run, ds, qs, ss, n):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{Tuple{c, Tuple{d, e}}, f}}}:
      (a, (b, ((busy.keep(run, m, n, e32, e33, c), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 36n), Nt.Mem.get(m, 36n), Nt.Wd.num{Th.Nexts.first(qs)}, e36, d), last.keep(qs, m, n, e37, e))), f)))

# FACT: the call that runs is one of the talk
def has.call(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: T.Mem(), h: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m)) -> {Ro.Table.get(~Pa.Offer, St.Talk.work(t), k) == Some{o} : Maybe<&2, Pa.Offer>}:
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{e, _}, _}, _}}}}: e

def steps.bottom(-ds: List<&2, Th.Call>, -m: T.Mem(), h: Steps(ds, m)) -> Bottom(m):
  (_, (_, (_, (_, (_, b))))) = h
  b
