# What the boards say is in the variables of a lane that decides
# ==============================================================
#
# Boarded of ./lanes_lane.bend says that to read the boards again from here comes to the very same. A lane decides once (./lanes_stage_once.bend), so the passes there are those of ./lanes_lane_reads.bend, whose end is known. For any lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/begins.bend as Be
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ./lanes_lane.bend as La
import ./lanes_lane_reads.bend as Rd
import ./lanes_lane_looks.bend as Lk
import ./lanes_stage_once.bend as So

def Xs() -> Data:
  List<&2, U32>

def Run(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St) -> Data:
  {Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{y} : Maybe<&2, Me.St>}

# what is in the variables. xs: the boards
def Told(+vs: Xs(), +xs: Xs()) -> Data:
  Gc.And(Bt.Board.read(vs, xs), Gc.And(Bt.Vars.has(vs, G.T2(), Bt.Pages(xs, 0)), Bt.Vars.has(vs, G.U0(), Bt.Full(xs, 0))))

# STATEMENT. u: how many lanes the last dispatch had, and w this one
def Law() -> Type:
  @+vs: Xs() -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+w: Nat -> @+u: Nat -> @+xs: Xs() -> @+y: Me.St -> @+j: Nat -> Le.Enough(vs) -> Gc.Le(w, 64n) -> Gc.Le(u, 64n) -> Bt.Knows(vs, bs, two, l, b, e) -> Bt.Vars.has(vs, G.Vars(), Gr.U(w)) -> Bt.Vars.has(vs, Ma.Run(), 1) -> Bt.Vars.has(vs, G.Stage(), 9) ->
    Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)) -> Bt.Shown(xs, 0n, bs, two, b, e) -> {List.length(&2, U32, xs) == Nat.min(u, w) : Nat} -> Run(l, vs, bs, y) -> La.Passes(j, Gr.U(l), y, Me.St{vs, bs}) -> Told(vs, xs)

# Its proof
# ---------

def same.vars(+a: Me.St, +b: Me.St, +e: {a == b : Me.St}) -> {C.St.vs(a) == C.St.vs(b) : Xs()}:
  Equal.cong(Me.St, Xs(), s => C.St.vs(s), a, b, e)

# us: the variables when it begins. ws: after the passes of the law on them
def told.of(+l: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +xs: Xs(), +j: Nat, +st: Bt.Vars.has(vs, G.Stage(), 9), +ps: La.Passes(j, Gr.U(l), Me.St{us, bs}, Me.St{vs, bs}), o: Rd.Out(l, xs, us, bs, Nil{})) -> Told(vs, xs):
  match o:
    case (+i, (+ws, (+qs, (_, (_, (+br, (+s9, +pg))))))):
      %same.vars(Me.St{ws, bs}, Me.St{vs, bs}, So.ends(i, j, Gr.U(l), Me.St{us, bs}, Me.St{ws, bs}, Me.St{vs, bs}, s9, st, qs, ps)) : Told(_, xs)
      (br, pg)

def told.begun(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w: Nat, +u: Nat, +xs: Xs(), +y: Me.St, +j: Nat, +en: Le.Enough(vs), +hw: Gc.Le(w, 64n), +hu: Gc.Le(u, 64n), +k: Bt.Knows(vs, bs, two, l, b, e), +vw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +st: Bt.Vars.has(vs, G.Stage(), 9),
    +sl: Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +ln: {List.length(&2, U32, xs) == Nat.min(u, w) : Nat}, +go: Run(l, vs, bs, y), +ps: La.Passes(j, Gr.U(l), y, Me.St{vs, bs}), p: Lk.Begun(vs, bs, l, u, w)) -> Told(vs, xs):
  match p:
    case (+us, (+run, (+cl, (+hj, _)))):
      told.of(l, vs, us, bs, xs, j, st, (%So.one.end(Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs), y, Me.St{us, bs}, go, run) : La.Passes(j, Gr.U(l), _, Me.St{vs, bs}); ps),
        Rd.reads()(us)(bs)(two)(l)(b)(e)(xs)(Nil{})((%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, w), ln) : Gc.Le(_, 64n); K.le.trans(Nat.min(u, w), u, 64n, Mx.min.l(u, w), hu)))(Lk.knows(vs, bs, two, l, b, e, us, run, en, k, Lk.keeps(Lk.Own(two, l, b), vs, bs, two, l, b, e, w, u, us, hw, hu, k, vw, ru, sl, run, Lk.own(vs, bs, two, l, b, e, k), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))(cl)(
          (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, w), ln) : Bt.Vars.has(us, G.J(), Gr.U(_)); hj))(sh)(Unit{})(Unit{}))

def told() -> Law():
  +vs => +bs => +two => +l => +b => +e => +w => +u => +xs => +y => +j => +en => +hw => +hu => +k => +vw => +ru => +st => +sl => +sh => +ln => +go => +ps => told.begun(vs, bs, two, l, b, e, w, u, xs, y, j, en, hw, hu, k, vw, ru, st, sl, sh, ln, go, ps, Be.begins()(vs)(bs)(two)(l)(b)(e)(w)(u)(hw)(hu)(k)(vw)(ru)(sl))
