# Link: a program without homes fits when its runtime is small
# =============================================================
#
# Linked.fits has five tests. Without homes all that they count comes from the runtime:
# few functions with few words, few labels, few bytes.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/limits.bend as Li
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/num_func.bend as Nf
import ../../Link/proofs/object.bend as Oj
import ../../../Build/proofs/kit.bend as K
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_sums.bend as Su
import ./status_labs.bend as Sl
import ../../Link/proofs/num_edit.bend as Snum_ed
import ../../Link/proofs/num_labels.bend as Num

# Numbers
# -------

# n doubled k times fits when n does with k bits less
def twice.bits(k: Nat, +w: Nat, +n: Nat, h: Kt.Yes(Nw.fits(w, n))) -> Kt.Yes(Nw.fits(Nat.add(k, w), Lk.Nat.twice(k, n))):
  match k:
    case 0n:
      h
    case 1n++j:
      %Kt.add.succ(j, w) : Kt.Yes(Nw.fits(_, Lk.Nat.twice(j, Nat.double(n))))
      twice.bits(j, 1n+w, Nat.double(n), Q.fits.double(n, w, h))

def and15(x: U32) -> Kt.Yes(Nat.is_le(U32.to_nat(U32.and(x, 15)), 15n)):
  match x:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, +r}}}}}:
      %Equal.sym(Word(28n), Word.and(28n, r, Word.zero(28n)), Word.zero(28n), Wo.and.zero(28n, r)) :
        Kt.Yes(Nat.is_le(U32.to_nat(U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), _}}}}}), 15n))
      {\{True: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @c2: Bool -> @d2: Bool -> Kt.Yes(Nat.is_le(U32.to_nat(U32{WCon{Bool.and(a2, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(c2, True{}), WCon{Bool.and(d2, True{}), Word.zero(28n)}}}}}), 15n))}(a, b, c, d)

# up to 15 numbers stay free after the runtime
def free.le(+n: Nat) -> Kt.Yes(Nat.is_le(Lk.Runtime.free(n), 15n)):
  and15(U32.sub(0, U32.from_nat(n)))

# The slots of the runtime
# ------------------------

def slots.is(+rt: Ob.Obj) -> {Lk.Runtime.slots(rt) == Lk.Funcs.slots(Nf.of.bodies(rt), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})) : List<&2, Lk.Slot>}:
  -t1 = Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})
  %Nf.home.funcs(Nt.Home.rt{}, rt, Nil{}) : {Lk.Funcs.slots(Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), t1) == Lk.Funcs.slots(_, t1) : List<&2, Lk.Slot>}
  {==}

def slots.names(+rt: Ob.Obj, +ms: Lk.Homes<Lk.Member>, h: Kt.Yes(Nat.is_le(Lk.Obj.count(rt), 255n))) -> Kt.Yes(Nat.is_le(Lk.Slots.short.size(Lk.Runtime.slots(rt), 0, ms), Su.Names.most(255n, 0n))):
  +k = Lk.Runtime.free(Lk.Obj.count(rt))
  +t1 = Lk.Funcs.slots(Nf.of.bodies(rt), Lk.Slots.free(k, Nil{}))
  %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), t1, slots.is(rt)) : Kt.Yes(Nat.is_le(Lk.Slots.short.size(_, 0, ms), Su.Names.most(255n, 0n)))
  Kt.le.trans(Lk.Slots.short.size(t1, 0, ms), Su.Names.most(List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), 0n), Su.Names.most(255n, 0n),
    Su.fns.names(Lk.Obj.bodies(rt), 0n, 0, k, ms),
    (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), Lk.Obj.count(rt), Snum_ed.count.len(rt)) : Kt.Yes(Nat.is_le(Su.Names.most(_, 0n), Su.Names.most(255n, 0n))); Su.names.mono(Lk.Obj.count(rt), 255n, 0n, h)))

# The tests
# ---------

# the sums of a program without homes
def Alone(+rt: Ob.Obj) -> Lk.Total:
  Lk.Total{Lk.Sum.add(Lk.Slots.sum(Lk.Runtime.slots(rt), 0), Lk.Sum.zero()), Nat.add(Lk.Slots.short.size(Lk.Runtime.slots(rt), 0, Lk.Homes.none(Lk.Member)), 0n)}

# what Linked.fits says when there is only the runtime
def Tests(+rt: Ob.Obj) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, 0n)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, Nat.add(Lk.Runtime.end(rt), 0n))), Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, 0n)),
    Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()))))), Lk.Total.fits(Alone(rt))))))

# The five tests, for any program. The kernel would evaluate the program to compare all of them at once
def Five(+a: Nat, +b: Nat, +c: Nat, +d: Lk.Labels, +e: Lk.Total) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, a)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, b)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, c)),
    Bool.and(Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(d)))), Lk.Total.fits(e)))))

def fits.five(+l: Lk.Linked) -> {Lk.Linked.fits(l) == Five(Lk.Linked.count(l), Lk.Linked.size(l), U32.to_nat(Lk.Linked.width(l)), Lk.Linked.labels(l), Lk.Linked.total(l)) : Bool}:
  {==}

def labels.is(rt: Ob.Obj) -> {Sc.count.labels(rt) == Sc.Tabs.labs(Oj.Obj.tabs(rt)) : Nat}:
  match rt:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      {==}

# FACT: it fits, when the runtime has at most 255 functions, whose types have numbers below
# 2^15, at most 127 labels, and nearly 2^32 bytes
def none.fits(+rt: Ob.Obj, +c: Kt.Yes(Nat.is_le(Lk.Obj.count(rt), 255n)), +t: Kt.Yes(So.Bodies.low(Oj.Obj.bs(rt), 32768)), +l: Kt.Yes(Nat.is_le(Sc.Tabs.labs(Oj.Obj.tabs(rt)), 127n)),
  +b: Kt.Yes(Nt.Nat.fits(65n+So.Bodies.room(Oj.Obj.bs(rt))))) -> Kt.Yes(Lk.Linked.fits(Nu.Parts.linked(rt, Nil{}))):
  +t12 = Lk.Obj.bodies(rt)
  +t11 = Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})
  -t7 = Nat.add(So.Bodies.room(Oj.Obj.bs(rt)), 60n)
  -t3 = Nat.add(Lk.Runtime.end(rt), 0n)
  +t2 = Lk.Obj.labels(rt)
  +t10 = Num.More(t2, Nil{})
  +t4 = Lk.Labels.more(t2, Lk.Labels.none())
  +t1 = Nu.Parts.linked(rt, Nil{})
  -t8 = Lk.Linked.labels(t1)
  -t6 = Lk.Linked.total(t1)
  -t5 = U32.to_nat(Lk.Linked.width(t1))
  +a4 = Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(t4))))
  +a5 = Lk.Total.fits(Alone(rt))
  %Equal.sym(Bool, Lk.Linked.fits(t1), Tests(rt), (%Equal.sym(Bool, Lk.Linked.fits(t1), Five(Lk.Linked.count(t1), Lk.Linked.size(t1), t5, t8, t6), fits.five(t1)) : {_ == Tests(rt) : Bool}; %Equal.sym(Nat, Lk.Linked.count(t1), 0n, {==}) : {Five(_, Lk.Linked.size(t1), t5, t8, t6) == Tests(rt) : Bool}; %Equal.sym(Nat, Lk.Linked.size(t1), t3, {==}) : {Five(0n, _, t5, t8, t6) == Tests(rt) : Bool}; %Equal.sym(Nat, t5, 0n, {==}) : {Five(0n, t3, _, t8, t6) == Tests(rt) : Bool}; %Equal.sym(Lk.Labels, t8, t4, {==}) : {Five(0n, t3, 0n, _, t6) == Tests(rt) : Bool}; %Equal.sym(Lk.Total, t6, Alone(rt), {==}) : {Five(0n, t3, 0n, t4, _) == Tests(rt) : Bool}; {==})) : Kt.Yes(_)
  Kt.and.i(Nt.Nat.fits(Lk.Nat.twice(5n, t3)), Bool.and(a4, a5), (%Equal.sym(Nat, t3, Lk.Runtime.end(rt), Kt.add.zero(Lk.Runtime.end(rt))) : Kt.Yes(Nt.Nat.fits(Lk.Nat.twice(5n, _))); Li.fits.back(Lk.Nat.twice(5n, Lk.Runtime.end(rt)), twice.bits(5n, 27n, Lk.Runtime.end(rt), Nw.fits.le(27n, Lk.Runtime.end(rt), 270n, Kt.both.le(Lk.Obj.count(rt), Lk.Runtime.free(Lk.Obj.count(rt)), 255n, 15n, c, free.le(Lk.Obj.count(rt))), {==})))), Kt.and.i(a4, a5, (+n = List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(t4)); Li.fits.back(Lk.Nat.twice(9n, n), twice.bits(9n, 23n, n, Nw.fits.le(23n, n, Sl.Tri(127n), (%Num.run.more(t2, Nil{}) : Kt.Yes(Nat.is_le(Kt.len(Num.Name(), Lk.Labels.others(_)), Sl.Tri(127n))); Kt.le.trans(Kt.len(Num.Name(), Lk.Labels.others(Num.Run(t10))), Sl.Tri(Kt.len(Num.Op, t10)), Sl.Tri(127n), Sl.others.len(t10), Sl.tri.mono(Kt.len(Num.Op, t10), 127n, (%Equal.sym(Nat, Kt.len(Num.Op, t10), Nat.add(Sc.count.labels(rt), 0n), Sl.ops.len(t2, Nil{})) : Kt.Yes(Nat.is_le(_, 127n)); %Equal.sym(Nat, Nat.add(Sc.count.labels(rt), 0n), Sc.count.labels(rt), Kt.add.zero(Sc.count.labels(rt))) : Kt.Yes(Nat.is_le(_, 127n)); (%Equal.sym(Nat, Sc.count.labels(rt), Sc.Tabs.labs(Oj.Obj.tabs(rt)), labels.is(rt)) : Kt.Yes(Nat.is_le(_, 127n)); l))))), {==})))), (+ss = Lk.Runtime.slots(rt); -t13 = U32.is_lt(U32.max(Lk.Slots.top(ss), 0), 32768); +z = Lk.Slots.size(ss); +m = Lk.Slots.short.size(ss, 0, Lk.Homes.none(Lk.Member)); -t9 = Bool.and(Nt.Nat.fits(5n+Nat.add(z, 0n)), Nt.Nat.fits(32n+Nat.add(m, 0n))); +r = So.Bodies.room(Oj.Obj.bs(rt)); %Equal.sym(Bool, Lk.Total.fits(Alone(rt)), Bool.and(t13, t9), {==}) : Kt.Yes(_); Kt.and.i(t13, t9, Su.max.low(Lk.Slots.top(ss), 0, 32768, (%Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(Nf.of.bodies(rt), t11), slots.is(rt)) : Kt.Yes(U32.is_lt(Lk.Slots.top(_), 32768)); Su.fns.low(t12, Nt.Home.rt{}, 0n, Lk.Runtime.free(Lk.Obj.count(rt)), 32768, Su.bodies.low(rt, 32768, t), {==})), {==}), Kt.and.i(Nt.Nat.fits(5n+Nat.add(z, 0n)), Nt.Nat.fits(32n+Nat.add(m, 0n)), (%Equal.sym(Nat, Nat.add(z, 0n), z, Kt.add.zero(z)) : Kt.Yes(Nt.Nat.fits(5n+_)); Li.fits.le(5n+z, 65n+r, (%Kt.add.comm(r, 60n) : Kt.Yes(Nat.is_le(z, _)); (+fr = t11; %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(Nf.of.bodies(rt), fr), slots.is(rt)) : Kt.Yes(Nat.is_le(Lk.Slots.size(_), t7)); %Equal.sym(Nat, Lk.Slots.size(Lk.Funcs.slots(Nf.of.bodies(rt), fr)), Nat.add(So.Bodies.room(t12), Lk.Slots.size(fr)), Su.fns.size(t12, Nt.Home.rt{}, 0n, fr)) : Kt.Yes(Nat.is_le(_, t7)); %Equal.sym(Nat, So.Bodies.room(t12), So.Bodies.room(Oj.Obj.bs(rt)), Su.bodies.room(rt)) : Kt.Yes(Nat.is_le(Nat.add(_, Lk.Slots.size(fr)), t7)); Kt.le.mono(So.Bodies.room(Oj.Obj.bs(rt)), Lk.Slots.size(fr), 60n, Su.free.size(Lk.Runtime.free(Lk.Obj.count(rt)), 15n, free.le(Lk.Obj.count(rt)))))), b)), (%Equal.sym(Nat, Nat.add(m, 0n), m, Kt.add.zero(m)) : Kt.Yes(Nt.Nat.fits(32n+_)); Li.fits.le(32n+m, 32n+Su.Names.most(255n, 0n), slots.names(rt, Lk.Homes.none(Lk.Member), c), {==})))))))
