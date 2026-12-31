# The end of a turn that gives one value
# ======================================
#
# LEMMA ends: Tested of ../../Machine/impl.bend with the end of the turn, after an operation that gives one word (Many is 1) and is neither a test nor one on floats: here goto_one. It writes the value into the frame that goes
# on, moves the place of the machine, and counts the turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/operand.bend as O
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj

# where the value goes: to is the frame, d the slot
def Spot(+to: U32, +d: U32) -> U32:
  O.Left(U32.add(to, d), 1n)

def Us(+nx: U32, +k: U32, +to: U32, +d: U32, +lo: U32, +hi: U32) -> Le.Sets():
  [Le.Known{Ma.Code(), J.Goto()}, Le.Known{Ma.Many.var(), 1}, Le.Known{Ma.Next(), nx}, Le.Known{Ma.Left(), k}, Le.Known{Ma.To(), to}, Le.Known{Ma.PD(), d}, Le.Known{Ma.RL(), lo}, Le.Known{Ma.RH(), hi}]

def Given(+to: U32, +d: U32, +lo: U32, +hi: U32) -> St.Stores():
  [St.Store{0, U32.add(Spot(to, d), 1), hi}, St.Store{0, Spot(to, d), lo}]

# the last turn of a dispatch: then the machine stops
def Counted(more: Bool, +k: U32) -> Le.Known:
  match more:
    case True{}:
      Le.Known{Ma.Left(), U32.sub(k, 1)}
    case False{}:
      Le.Known{Ma.Run(), 0}

def New(+more: Bool, +nx: U32, +k: U32, +to: U32, +d: U32) -> Le.Sets():
  [Counted(more, k), Le.Known{Ma.Pc(), nx}, Le.Known{Ma.U(), Spot(to, d)}]

def End.vars() -> List<&2, U32>:
  [Ma.U(), Ma.Pc(), Ma.Left(), Ma.Run()]

def new.ok(more: Bool, +nx: U32, +k: U32, +to: U32, +d: U32) -> Gc.And(Le.Yes(Le.Sets.ok(New(more, nx, k, to, d))), Le.Yes(Le.Sets.of(New(more, nx, k, to, d), End.vars()))):
  match more:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def shl(+x: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, 1) == Some{O.Left(x, 1n)} : Maybe<&2, U32>}:
  Wo.shl(x, 1)

# the value
def given(+zs: List<&2, U32>, +z: Mm.Buffers, +nx: U32, +k: U32, +to: U32, +d: U32, +lo: U32, +hi: U32, +r: Le.Room(zs), +i1: W.In(z, 0, Spot(to, d)), +i2: W.In(z, 0, U32.add(Spot(to, d), 1))) ->
  T.Go(Ma.Given(), Us(nx, k, to, d, lo, hi), zs, Nil{}, z, Some{Me.St{Le.Puts(Con{Le.Known{Ma.U(), Spot(to, d)}, Us(nx, k, to, d, lo, hi)}, zs), St.After(Given(to, d, lo, hi), z)}}):
  +u0 = {Us(nx, k, to, d, lo, hi) : Le.Sets()}
  +j = {Spot(to, d) : U32}
  +u1 = {Con{Le.Known{Ma.U(), j}, u0} : Le.Sets()}
  +fin = {Some{Me.St{Le.Puts(u1, zs), St.After(Given(to, d, lo, hi), z)}} : R.End()}
  +two = {Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())) : Sh.Code}
  +c3 = {G.When(Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), two) : Sh.Code}
  +c2 = {Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), c3) : Sh.Code}
  +c1 = {Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), c2) : Sh.Code}
  +c0 = {Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), c1) : Sh.Code}
  T.go.yes(Ma.V(Ma.Many.var()), c0, u0, zs, Nil{}, z, 1, fin, r, {==}, Unit{}, {==}, {==},
    T.go.set(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), c1, u0, zs, Nil{}, z, j, fin, r, {==}, Unit{}, T.ev.op(Sh.Bin.shl{}, Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), Ma.K(1), u0, zs, Nil{}, z, U32.add(to, d), 1, j, {==}, {==}, shl(U32.add(to, d))),
      T.go.put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), c2, u1, zs, Nil{}, z, j, lo, fin, r, {==}, Unit{}, {==}, {==}, i1,
        T.go.put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), c3, u1, zs, [St.Store{0, j, lo}], z, U32.add(j, 1), hi, fin, r, {==}, (i1, Unit{}), {==}, {==}, i2,
          T.go.no(Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), two, u1, zs, Given(to, d, lo, hi), z, 0, r, {==}, (i2, (i1, Unit{})), {==}, {==})))))

# the place and the count
def counted(more: Bool, +us: Le.Sets(), +zs: List<&2, U32>, +cs: St.Stores(), +z: Mm.Buffers, +k: U32, +r: Le.Room(zs), +ok: Le.Yes(Le.Sets.ok(us)), +t: St.There(cs, z), +hk: T.Ev(Ma.V(Ma.Left()), us, zs, cs, z, k), +e: {U32.is_ne(k, 0) == more : Bool}) ->
  T.Go(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, us, zs, cs, z, Some{Me.St{Le.Puts(Con{Counted(more, k), us}, zs), St.After(cs, z)}}):
  match more:
    case True{}:
      +ws = {Le.Puts(Con{Le.Known{Ma.Left(), U32.sub(k, 1)}, us}, zs) : List<&2, U32>}
      Lj.when.yes(Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Le.Puts(us, zs), St.After(cs, z), k, ws, St.After(cs, z), T.ev.is(Ma.V(Ma.Left()), us, zs, cs, z, k, r, ok, t, hk), e,
        T.go.set(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End(), us, zs, cs, z, U32.sub(k, 1), Some{Me.St{ws, St.After(cs, z)}}, r, ok, t, T.ev.op(Sh.Bin.sub{}, Ma.V(Ma.Left()), Ma.K(1), us, zs, cs, z, k, 1, U32.sub(k, 1), hk, {==}, {==}), {==}))
    case False{}:
      +ws = {Le.Puts(Con{Le.Known{Ma.Run(), 0}, us}, zs) : List<&2, U32>}
      Lj.when.no(Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Le.Puts(us, zs), St.After(cs, z), k, ws, St.After(cs, z), T.ev.is(Ma.V(Ma.Left()), us, zs, cs, z, k, r, ok, t, hk), e,
        T.go.set(Ma.Run(), Ma.K(0), Ma.End(), us, zs, cs, z, 0, Some{Me.St{ws, St.After(cs, z)}}, r, ok, t, {==}, {==}))

def on.top(more: Bool, +nx: U32, +k: U32, +to: U32, +d: U32, +us: Le.Sets(), +zs: List<&2, U32>) -> {Le.Puts(Con{Counted(more, k), Con{Le.Known{Ma.Pc(), nx}, Con{Le.Known{Ma.U(), Spot(to, d)}, us}}}, zs) == Le.Puts(New(more, nx, k, to, d), Le.Puts(us, zs)) : List<&2, U32>}:
  match more:
    case True{}:
      {==}
    case False{}:
      {==}

def all(+more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +nx: U32, +k: U32, +to: U32, +d: U32, +lo: U32, +hi: U32, +r: Le.Room(zs), +i1: W.In(z, 0, Spot(to, d)), +i2: W.In(z, 0, U32.add(Spot(to, d), 1)), +e: {U32.is_ne(k, 0) == more : Bool}) ->
  T.Go(Ma.Tested(Ks.Turn.tail()), Us(nx, k, to, d, lo, hi), zs, Nil{}, z, Some{Me.St{Le.Puts(New(more, nx, k, to, d), Le.Puts(Us(nx, k, to, d, lo, hi), zs)), St.After(Given(to, d, lo, hi), z)}}):
  +u0 = {Us(nx, k, to, d, lo, hi) : Le.Sets()}
  +j = {Spot(to, d) : U32}
  +u1 = {Con{Le.Known{Ma.U(), j}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{Ma.Pc(), nx}, u1} : Le.Sets()}
  +vs = {Le.Puts(u0, zs) : List<&2, U32>}
  +cs = {Given(to, d, lo, hi) : St.Stores()}
  +t = {(i2, (i1, Unit{})) : St.There(cs, z)}
  +fin = {Some{Me.St{Le.Puts(New(more, nx, k, to, d), vs), St.After(cs, z)}} : R.End()}
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +gi = given(zs, z, nx, k, to, d, lo, hi, r, i1, i2)
  +run = {R.if.yes(o => {o == Some{Me.St{Le.Puts(u1, zs), St.After(cs, z)}} : R.End()}, Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, vs, z, 1, T.ev.is(Ks.Tested.e2(), u0, zs, Nil{}, z, 1, r, {==}, Unit{}, {==}), {==}, gi) : J.Runs(b, vs, z, Le.Puts(u1, zs), St.After(cs, z))}
  R.if.no(o => {o == fin : R.End()}, Ks.Tested.e1(), Ks.Tested.b1(), b, Ks.Turn.tail(), 0, 0, vs, z, 0, T.ev.is(Ks.Tested.e1(), u0, zs, Nil{}, z, 0, r, {==}, Unit{}, {==}), {==},
    R.then(o => {o == fin : R.End()}, Me.Code.run(b, 0, 0, 0, vs, z), Ks.Turn.tail(), 0, 0, Le.Puts(u1, zs), St.After(cs, z), run,
      T.go.set(Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, u1, zs, cs, z, nx, fin, r, {==}, t, {==}, Equal.trans(R.End(), Me.Code.run(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, 0, 0, 0, Le.Puts(u2, zs), St.After(cs, z)), Some{Me.St{Le.Puts(Con{Counted(more, k), u2}, zs), St.After(cs, z)}}, fin, counted(more, u2, zs, cs, z, k, r, {==}, t, {==}, e),
        Equal.cong(List<&2, U32>, R.End(), q => Some{Me.St{q, St.After(cs, z)}}, Le.Puts(Con{Counted(more, k), u2}, zs), Le.Puts(New(more, nx, k, to, d), vs), on.top(more, nx, k, to, d, u0, zs))))))

# LEMMA
def ends(+more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +nx: U32, +k: U32, +to: U32, +d: U32, +lo: U32, +hi: U32, +r: Le.Room(zs), +h: Le.Has.all(Us(nx, k, to, d, lo, hi), zs), +i1: W.In(z, 0, Spot(to, d)), +i2: W.In(z, 0, U32.add(Spot(to, d), 1)), +e: {U32.is_ne(k, 0) == more : Bool}) ->
  J.Runs(Ma.Tested(Ks.Turn.tail()), zs, z, Le.Puts(New(more, nx, k, to, d), zs), St.After(Given(to, d, lo, hi), z)):
  %Le.selfs(Us(nx, k, to, d, lo, hi), zs, h) : J.Runs(Ma.Tested(Ks.Turn.tail()), _, z, Le.Puts(New(more, nx, k, to, d), _), St.After(Given(to, d, lo, hi), z))
  all(more, zs, z, nx, k, to, d, lo, hi, r, i1, i2, e)

def sets(+more: Bool, +zs: List<&2, U32>, +nx: U32, +k: U32, +to: U32, +d: U32) -> J.Sets(zs, Le.Puts(New(more, nx, k, to, d), zs), End.vars()):
  (New(more, nx, k, to, d), ({==}, new.ok(more, nx, k, to, d)))
