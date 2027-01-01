# A turn, as So.Early tells it
# ============================
#
# From a turn of the machine, whatever its other variables are, to the variables after it: B.Ran of ./lanes_boots.bend. stop: the turn was the last one of its dispatch, and then it may leave any status.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_answer.bend as Am
import ../../Machine/proofs/may_start.bend as Mst
import ../../Machine/proofs/answers.bend as An
import ../../Machine/proofs/starts.bend as Be
import ../../Machine/proofs/group_turn.bend as Gt
import ./lane_group.bend as Lg
import ./lanes_boots.bend as B
import ./lanes_state.bend as S
import ./lanes_ticks.bend as Ti

def Vs() -> Data:
  List<&2, U32>

# The variables one by one
# ------------------------

def Head(vs: Vs()) -> U32:
  match vs:
    case Nil{}:
      0
    case Con{x, _}:
      x

def Rest(vs: Vs()) -> Vs():
  match vs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def Tab(n: Nat, +vs: Vs()) -> Vs():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Head(vs), Tab(p, Rest(vs))}

def Less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def tab(n: Nat, vs: Vs(), e: {List.length(&2, U32, vs) == n : Nat}) -> {vs == Tab(n, vs) : Vs()}:
  match n vs e:
    case 0n Nil{} _:
      {==}
    case 0n Con{x, r} e:
      K.ff({Con{x, r} == Nil{} : Vs()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+List.length(&2, U32, r), 0n, e))
    case 1n+p Nil{} e:
      K.ff({Nil{} == Tab(1n+p, Nil{}) : Vs()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+p, 0n, Equal.sym(Nat, 0n, 1n+p, e)))
    case 1n++p Con{+x, +r} e:
      Equal.cong(Vs(), Vs(), l => Con{x, l}, r, Tab(p, r), tab(p, r, Equal.cong(Nat, Nat, n => Less(n), 1n+List.length(&2, U32, r), 1n+p, e)))

# The turn
# --------

# the turn from any variables that say where the machine is
def Goes(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+y3: U32 -> @+y9: U32 -> @+y10: U32 -> @+y11: U32 -> @+y12: U32 -> @+y13: U32 -> @+y14: U32 -> @+y15: U32 -> @+y16: U32 -> @+y17: U32 -> @+y18: U32 -> @+y19: U32 -> @+y20: U32 -> @+y21: U32 -> @+y22: U32 -> @+y23: U32 -> @+y24: U32 -> @+y25: U32 -> @+y26: U32 -> @+y27: U32 -> T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2})

def plain(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: St.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Goes(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2):
  +run => +left => +y3 => +y9 => +y10 => +y11 => +y12 => +y13 => +y14 => +y15 => +y16 => +y17 => +y18 => +y19 => +y20 => +y21 => +y22 => +y23 => +y24 => +y25 => +y26 => +y27 => K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}), My.Fine(two, Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), t(run)(left)(y3)(y9)(y10)(y11)(y12)(y13)(y14)(y15)(y16)(y17)(y18)(y19)(y20)(y21)(y22)(y23)(y24)(y25)(y26)(y27))

def reads(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: An.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Goes(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2):
  +run => +left => +y3 => +y9 => +y10 => +y11 => +y12 => +y13 => +y14 => +y15 => +y16 => +y17 => +y18 => +y19 => +y20 => +y21 => +y22 => +y23 => +y24 => +y25 => +y26 => +y27 => K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}), Am.Fine(two, Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), t(run)(left)(y3)(y9)(y10)(y11)(y12)(y13)(y14)(y15)(y16)(y17)(y18)(y19)(y20)(y21)(y22)(y23)(y24)(y25)(y26)(y27))

def sets(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: Be.step_Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)) -> Goes(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2):
  +run => +left => +y3 => +y9 => +y10 => +y11 => +y12 => +y13 => +y14 => +y15 => +y16 => +y17 => +y18 => +y19 => +y20 => +y21 => +y22 => +y23 => +y24 => +y25 => +y26 => +y27 => K.p2.fst(T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}), Mst.Fine(two, Ma.Turn(), 0, 0, [run, left, pc, y3, fp, alt, sp, two, acc, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27], m), t(run)(left)(y3)(y9)(y10)(y11)(y12)(y13)(y14)(y15)(y16)(y17)(y18)(y19)(y20)(y21)(y22)(y23)(y24)(y25)(y26)(y27))

def After(+i: U32, +stop: Bool, +two: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> T.Kept:
  T.Kept{T.Go.run(i, Bool.pick(U32, stop, 0, 1)), T.Go.left(i), pc2, fp2, alt2, sp2, two, acc2, m2}

def Knows(+vs: Vs(), +i: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> Data:
  Gc.And(S.Vars.cpu(vs, S.Cpu{pc, fp, alt, sp, acc}), Gc.And(S.Vars.has(vs, Ma.Two(), two), Gc.And(S.Vars.has(vs, Ma.Run(), 1), S.Vars.has(vs, Ma.Left(), i))))

def words(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +i: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: Goes(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), h: Gc.And(Gc.And({x0 == 1 : U32}, {x1 == i : U32}), Gc.And(Gc.And({x2 == pc : U32}, {x4 == fp : U32}), Gc.And(Gc.And({x5 == alt : U32}, {x6 == sp : U32}), Gc.And({x7 == two : U32}, {x8 == acc : U32}))))) ->
  T.Is(R.Run(Ma.Turn(), 0, 0, [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2)):
  ((e0, e1), ((e2, e4), ((e5, e6), (e7, e8)))) = h
  %Equal.sym(U32, x0, 1, e0) : T.Is(R.Run(Ma.Turn(), 0, 0, [_, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x1, i, e1) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, _, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x2, pc, e2) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, i, _, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x4, fp, e4) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, i, pc, x3, _, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x5, alt, e5) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, i, pc, x3, fp, _, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x6, sp, e6) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, i, pc, x3, fp, alt, _, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x7, two, e7) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, i, pc, x3, fp, alt, sp, _, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  %Equal.sym(U32, x8, acc, e8) : T.Is(R.Run(Ma.Turn(), 0, 0, [1, i, pc, x3, fp, alt, sp, two, _, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27], m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  t(1)(i)(x3)(x9)(x10)(x11)(x12)(x13)(x14)(x15)(x16)(x17)(x18)(x19)(x20)(x21)(x22)(x23)(x24)(x25)(x26)(x27)

def one(+x: U32, +y: U32, e: {Some{x} == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, e)

def tabbed(+vs: Vs(), +i: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: Goes(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), h: Knows(Tab(28n, vs), i, two, pc, fp, alt, sp, acc)) -> T.Is(R.Run(Ma.Turn(), 0, 0, Tab(28n, vs), m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2)):
  ((a2, (a4, (a5, (a6, a8)))), (a7, (a0, a1))) = h
  words(Head(vs), Head(Rest(vs)), Head(Rest(Rest(vs))), Head(Rest(Rest(Rest(vs)))), Head(Rest(Rest(Rest(Rest(vs))))), Head(Rest(Rest(Rest(Rest(Rest(vs)))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))))))))))))))))))))), Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))))))))))))))))))))))), i, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, t,
    ((one(Head(vs), 1, a0), one(Head(Rest(vs)), i, a1)), ((one(Head(Rest(Rest(vs))), pc, a2), one(Head(Rest(Rest(Rest(Rest(vs))))), fp, a4)), ((one(Head(Rest(Rest(Rest(Rest(Rest(vs)))))), alt, a5), one(Head(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))), sp, a6)), (one(Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs)))))))), two, a7), one(Head(Rest(Rest(Rest(Rest(Rest(Rest(Rest(Rest(vs))))))))), acc, a8))))))

def run.of(+vs: Vs(), +i: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: Goes(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), +full: B.Full(vs, Ma.Vars.count()), h: Knows(vs, i, two, pc, fp, alt, sp, acc)) -> T.Is(R.Run(Ma.Turn(), 0, 0, vs, m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2)):
  +e = {tab(28n, vs, full) : {vs == Tab(28n, vs) : Vs()}}
  %Equal.sym(Vs(), vs, Tab(28n, vs), e) : T.Is(R.Run(Ma.Turn(), 0, 0, _, m), After(i, stop, two, pc2, fp2, alt2, sp2, acc2, m2))
  tabbed(vs, i, two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, t, (%e : Knows(_, i, two, pc, fp, alt, sp, acc); h))

# What is there after it
# ----------------------

def more.of(+vs: Vs(), +r: U32, +l: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, h: {T.Seen(Some{Me.St{vs, m}}) == Some{T.Kept{r, l, pc, fp, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>}) -> Gc.And(S.Vars.has(vs, Ma.Two(), two), Gc.And(S.Vars.has(vs, Ma.Run(), r), S.Vars.has(vs, Ma.Left(), l))):
  Ti.peel0(vs => Gc.And(S.Vars.has(vs, Ma.Two(), two), Gc.And(S.Vars.has(vs, Ma.Run(), r), S.Vars.has(vs, Ma.Left(), l))), vs, m, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, h, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 => +e =>
    (Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x7, two, Equal.cong(T.Kept, U32, k => Ti.Kept.two(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))), (Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x0, r, Equal.cong(T.Kept, U32, k => Ti.Kept.run(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, x1, l, Equal.cong(T.Kept, U32, k => Ti.Kept.left(k), T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, K.some.inj(T.Kept, T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}, T.Kept{r, l, pc, fp, alt, sp, two, acc, m}, e))))))

# a turn that goes on has the status 0
def Status(stop: Bool, +q: U32) -> Data:
  match stop:
    case True{}:
      Unit
    case False{}:
      {q == 0 : U32}

def On(+ws: Vs(), +i: U32, +q: U32) -> Data:
  Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, i)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(i, 1)))), S.Vars.has(ws, Ma.Run(), 0))

def end.stop(b: Bool, +ws: Vs(), +i: U32, +q: U32, h: S.Vars.has(ws, Ma.Run(), Bool.pick(U32, b, 0, 0))) -> On(ws, i, q):
  match b h:
    case True{} x:
      Inr{x}
    case False{} x:
      Inr{x}

def end.goes(b: Bool, +ws: Vs(), +i: U32, +e: {U32.is_lt(0, i) == b : Bool}, h: S.Vars.has(ws, Ma.Run(), Bool.pick(U32, b, 1, 0)), l: S.Vars.has(ws, Ma.Left(), Bool.pick(U32, b, U32.sub(i, 1), i))) -> On(ws, i, 0):
  match b e h l:
    case True{} e x y:
      Inl{(e, (x, y))}
    case False{} _ x _:
      Inr{x}

def end.any(stop: Bool, +ws: Vs(), +i: U32, +q: U32, st: Status(stop, q), h: S.Vars.has(ws, Ma.Run(), T.Go.run(i, Bool.pick(U32, stop, 0, 1))), l: S.Vars.has(ws, Ma.Left(), T.Go.left(i))) -> On(ws, i, q):
  match stop st h:
    case True{} _ h0:
      end.stop(U32.is_ne(i, 0), ws, i, q, h0)
    case False{} e h0:
      %Equal.sym(U32, q, 0, e) : On(ws, i, _)
      end.goes(U32.is_ne(i, 0), ws, i, Lg.less(i), h0, l)

# THE TURN: it runs, and leaves the machine y and the buffers w
def Ran(+two: Nat, +vs: Vs(), +i: U32, +u: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +q: U32) -> Data:
  Hp.Ex(B.Vars(), ws => Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, B.Ran(ws, two, y, i, q)))

def more.ran(+stop: Bool, +n: Nat, +ws: Vs(), +i: U32, +q: U32, +st: Status(stop, q), h: Gc.And(S.Vars.has(ws, Ma.Two(), Gr.U(n)), Gc.And(S.Vars.has(ws, Ma.Run(), T.Go.run(i, Bool.pick(U32, stop, 0, 1))), S.Vars.has(ws, Ma.Left(), T.Go.left(i))))) ->
  Gc.And(S.Vars.has(ws, Ma.Two(), Gr.U(n)), On(ws, i, q)):
  (tw, (ru, le)) = h
  (tw, end.any(stop, ws, i, q, st, ru, le))

def left.ran(+n: Nat, +vs: Vs(), +i: U32, +q: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +st: Status(stop, q), +full: B.Full(vs, Ma.Vars.count()), h: Ti.Left(R.Run(Ma.Turn(), 0, 0, vs, m), After(i, stop, Gr.U(n), pc2, fp2, alt2, sp2, acc2, m2))) ->
  Ran(n, vs, i, m, S.Cpu{pc2, fp2, alt2, sp2, acc2}, m2, q):
  (+ws, (+run, +seen)) = h
  (ws, (run, (Lg.full.back(ws, Gt.turn.full(vs, m, ws, m2, Lg.full.to(vs, full), run)),
    (Ti.cpu.of(ws, T.Go.run(i, Bool.pick(U32, stop, 0, 1)), T.Go.left(i), pc2, fp2, alt2, sp2, Gr.U(n), acc2, m2, seen), more.ran(stop, n, ws, i, q, st, more.of(ws, T.Go.run(i, Bool.pick(U32, stop, 0, 1)), T.Go.left(i), pc2, fp2, alt2, sp2, Gr.U(n), acc2, m2, seen))))))

def turn(+n: Nat, +vs: Vs(), +i: U32, +q: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, t: Goes(Gr.U(n), pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2), +st: Status(stop, q), rn: B.Runs(vs, n, S.Cpu{pc, fp, alt, sp, acc}, i)) ->
  Ran(n, vs, i, m, S.Cpu{pc2, fp2, alt2, sp2, acc2}, m2, q):
  (+full, kn) = rn
  left.ran(n, vs, i, q, m, stop, pc2, fp2, alt2, sp2, acc2, m2, st, full, Ti.left(R.Run(Ma.Turn(), 0, 0, vs, m), After(i, stop, Gr.U(n), pc2, fp2, alt2, sp2, acc2, m2), run.of(vs, i, Gr.U(n), pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2, t, full, kn)))
