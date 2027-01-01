# The checked runs of the runtime between two turns of the program
# ================================================================
#
# Turn.out of ../group.bend calls Rt.done at the end of a turn, then Rt.alloc for the next input, then Rt.run. Ways.hops.law of ./lanes_hops.bend speaks of a run of Native that keeps a rule (./lanes_runs.bend, Kept). Here is which rule each one keeps, with no fork and with a right heap at each mark:
#
#   Quiet(y)   both words Two of ./lanes_done_parts.bend are shut: how many frames are watched, and the spare one. Rt.alloc never asks Rt.collect, so it does not touch them
#   Spare(y)   the spare word alone is shut. Rt.done and Rt.run make cells, so they may ask Rt.collect, and this stores the number of the watched frames again. So that word can not be shut. It is 0, and what is stored is 0: the turns have to say this
#              (the clause Zero in handover/gaps/X2.txt)
#
# LEMMA alloc: Alloc.law of ./lanes_part_laws.bend from Alloc.keeps.law and Alloc.enough.law. Done.run.law and Run.run.law: the same for the two others.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_grows.bend as Cg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Select/proofs/own/deep.bend as Dd
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ./lane_done_way.bend as Dl
import ./lane_first.bend as Lf
import ./lane_run_way.bend as Rw
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_now.bend as N
import ./lanes_part_laws.bend as Pl
import ./lanes_runs.bend as Kn
import ./lanes_says.bend as Sy
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The two rules
# -------------

# the words a and b may not be stored, no frame is made, and the heap is right at each mark
def Two.rule(+a: Nat, +b: Nat) -> Ck.Rule:
  Ck.Rule{0n, Nil{}, Nil{}, [Ck.Span{a, 1n}, Ck.Span{b, 1n}], Some{Nil{}}, True{}}

def Quiet(+y: Rt.Layout) -> Ck.Rule:
  Two.rule(Nat.sub(Rt.Layout.start(y), 960n), Nat.sub(Rt.Layout.start(y), 1n))

# only the spare word may not be stored
def Spare(+y: Rt.Layout) -> Ck.Rule:
  Ck.Rule{0n, Nil{}, Nil{}, [Ck.Span{Nat.sub(Rt.Layout.start(y), 1n), 1n}], Some{Nil{}}, True{}}

def Most(+x: Dp.Bytes()) -> Nat:
  Pl.Fuel(x)

# Rt.alloc
# --------

# what holds where Rt.alloc is called, as in Alloc.law
def Allocs(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +v: Mm.Buffers, +ds: List<&2, Nat>, +l: Ls.Lane(), +w: Nat, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: Spots(), +old: Spots(), +c: Nt.Ins) -> Data:
  +ev = Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds)
  Gc.And(L.Turn.at(z, X.Start(f, x), xs), Gc.And({Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, Gc.And(Ss.T(Op.Next.is_good(f)), Gc.And(Dp.Room(z, ev, l, w, us, m, r, pg, new, old, v), Gc.And(Ow.Holds(Ls.own(l), Op.Next.tree(f), m, new, old, Gc.Regs.next(r)),
    {Wk.Code(Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{Dp.Len(x)}], I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>})))))

# LAW, open, MINE
def Alloc.keeps.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+xs: X.Bs() -> @+v: Mm.Buffers -> @+ds: List<&2, Nat> -> @+l: Ls.Lane() -> @+w: Nat -> @+us: Words() -> @+m: Words() -> @+r: Gc.Regs -> @+pg: Nat -> @+new: Spots() -> @+old: Spots() -> @+c: Nt.Ins ->
    Allocs(z, f, x, xs, v, ds, l, w, us, m, r, pg, new, old, c) -> Kn.Kept(Quiet(N.Prog.layout(X.Fixed.g(z))), Most(x), Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, [Nt.Wd.num{Dp.Len(x)}], c)

# LAW, open, MINE. Room has Ca.Space, and this says that the registers keep the limit of the program
def Alloc.enough.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+xs: X.Bs() -> @+v: Mm.Buffers -> @+ds: List<&2, Nat> -> @+l: Ls.Lane() -> @+w: Nat -> @+us: Words() -> @+m: Words() -> @+r: Gc.Regs -> @+pg: Nat -> @+new: Spots() -> @+old: Spots() -> @+c: Nt.Ins ->
    Allocs(z, f, x, xs, v, ds, l, w, us, m, r, pg, new, old, c) -> Pl.Enough(z, Quiet(N.Prog.layout(X.Fixed.g(z))), Most(x), Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, [Nt.Wd.num{Dp.Len(x)}], c)

# What the rules shut
# -------------------

# the word a is in the one word from a on
def in.self(+a: Nat, +r: Bool) -> {((Nat.is_le(a, Nat.add(a, 0n)) && Nat.is_lt(Nat.add(a, 0n), 1n+a)) || r) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {((Nat.is_le(a, _) && Nat.is_lt(_, 1n+a)) || r) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(a, a), True{}, K.le.refl(a)) : {((_ && Nat.is_lt(a, 1n+a)) || r) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(a, 1n+a), True{}, K.le.lt(a, 1n+a, K.le.refl(a))) : {(_ || r) == True{} : Bool}
  {==}

def in.next(+p: Bool, +q: Bool, h: {(q || False{}) == True{} : Bool}) -> {(p || (q || False{})) == True{} : Bool}:
  %Equal.sym(Bool, q || False{}, True{}, h) : {(p || _) == True{} : Bool}
  K.or.t(p)

# a place of one word that is shut, whatever z says
def shut.one(z: Bool, +i: Bool, +r: Bool, +e: {i == True{} : Bool}, h: {r == True{} : Bool}) -> {((Bool.not(z && (True{} && Bool.not(i))) && True{}) && r) == True{} : Bool}:
  match z:
    case False{}:
      h
    case True{}:
      %Equal.sym(Bool, i, True{}, e) : {((Bool.not(True{} && (True{} && Bool.not(_))) && True{}) && r) == True{} : Bool}
      h

# at x: whether x is among the words a and b
def At(+a: Nat, +b: Nat, +x: Nat) -> Bool:
  Ck.In([Ck.Span{a, 1n}, Ck.Span{b, 1n}], x)

def two.shut(+a: Nat, +b: Nat) -> {Sy.Shut([Gc.Spot{a, 1n}, Gc.Spot{b, 1n}], Two.rule(a, b)) == True{} : Bool}:
  +x = Nat.add(b, 0n)
  +q = Nat.is_le(b, x) && Nat.is_lt(x, 1n+b)
  shut.one(Nat.is_le(0n, Nat.add(a, 0n)), At(a, b, Nat.add(a, 0n)), Sy.Shut([Gc.Spot{b, 1n}], Two.rule(a, b)), in.self(a, Ck.In([Ck.Span{b, 1n}], Nat.add(a, 0n))),
    shut.one(Nat.is_le(0n, x), At(a, b, x), True{}, in.next(Nat.is_le(a, x) && Nat.is_lt(x, 1n+a), q, in.self(b, False{})), {==}))

# LEMMA
def keeps.quiet(+y: Rt.Layout) -> Pl.Keeps(Quiet(y), y):
  ({==}, ({==}, two.shut(Nat.sub(Rt.Layout.start(y), 960n), Nat.sub(Rt.Layout.start(y), 1n))))

# LEMMA
def alloc(keeps: Alloc.keeps.law(), enough: Alloc.enough.law()) -> Pl.Alloc.law():
  +z => +f => +x => +xs => +v => +ds => +l => +w => +us => +m => +r => +pg => +new => +old => +c => +t => +i => +g => +ro => +ho => +e =>
    +all = {(t, (i, (g, (ro, (ho, e))))) : Allocs(z, f, x, xs, v, ds, l, w, us, m, r, pg, new, old, c)}
    (Quiet(N.Prog.layout(X.Fixed.g(z))), (keeps.quiet(N.Prog.layout(X.Fixed.g(z))), (keeps(z)(f)(x)(xs)(v)(ds)(l)(w)(us)(m)(r)(pg)(new)(old)(c)(all), enough(z)(f)(x)(xs)(v)(ds)(l)(w)(us)(m)(r)(pg)(new)(old)(c)(all))))
