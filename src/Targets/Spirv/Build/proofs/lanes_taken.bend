# The end of a turn that Before took
# ==================================
#
# When Before did the turn itself (Taken is 1), the operation is not done. LEMMA jumps: Jumps of ../../Machine/group.bend is then Before, and the mark is taken off. LEMMA ends: the operation gave no value (Many is 0), so the end of the turn only
# moves the place of the machine and counts the turn. LEMMA turn: the whole turn, for each of the three jumps.

import Base
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_jumps.bend as J
import ./lanes_last_jump.bend as Lj
import ./lanes_pass_behind.bend as Bh
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_jump_steps.bend as Js
import ./lanes_turn_end.bend as Te

def Fin(+vs: List<&2, U32>, +v: Mm.Buffers) -> Maybe<&2, Me.St>:
  Some{Me.St{vs, v}}

# LEMMA
def jumps(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +f: U32, +sp: S.Vars.has(Lj.Start(vs), Ma.Sp(), 1), +bef: J.Runs(G.Before(), Lj.Start(vs), v, ws, u), +ht: S.Vars.has(ws, G.Taken(), 1), +hf: S.Vars.has(ws, G.Fail(), 0)) ->
  J.Runs(G.Jumps(), vs, v, Me.With(U32, ws, G.Goes(), 0, 0), u):
  Lj.pair(G.When(G.Safe(), G.Before()), Lj.Tail(), Lj.Start(vs), v, ws, u, Me.With(U32, ws, G.Goes(), 0, 0), u, Js.before.run(vs, v, ws, u, sp, bef),
    Lj.pair(G.When(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Lj.Works(), Lj.Stops())), Ma.Let(G.Goes(), G.K(0), Ma.End()), ws, u, ws, u, Me.With(U32, ws, G.Goes(), 0, 0), u,
      Lj.when.no(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Lj.Works(), Lj.Stops()), Ma.End(), ws, u, 0, ws, u, R.bin(Sh.Bin.eq{}, G.Changed(), G.K(0), ws, u, 1, 0, 0, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ws, u, 1, 0, 1, ht, hf, {==}), {==}, {==}), {==}, {==}), {==}))

def New(+more: Bool, +nx: U32, +k: U32) -> Le.Sets():
  [Te.Counted(more, k), Le.Known{Ma.Pc(), nx}]

def End.vars() -> List<&2, U32>:
  [Ma.Pc(), Ma.Left(), Ma.Run()]

def low(o: Bh.Jump) -> {U32.is_lt(Bh.Number(o), 6) == False{} : Bool}:
  match o:
    case Bh.Jump.one{}:
      {==}
    case Bh.Jump.two{}:
      {==}
    case Bh.Jump.goto{}:
      {==}

def high(o: Bh.Jump) -> {U32.is_lt(Bh.Number(o), 71) == True{} : Bool}:
  match o:
    case Bh.Jump.one{}:
      {==}
    case Bh.Jump.two{}:
      {==}
    case Bh.Jump.goto{}:
      {==}

def lower(+o: Bh.Jump, +zs: List<&2, U32>, +z: Mm.Buffers, +c: U32, +m: U32, +b: Bool, +hc: S.Vars.has(zs, Ma.Code(), c), +co: Js.Codes(o, c), +h: {U32.is_lt(Bh.Number(o), m) == b : Bool}) -> R.Is(Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(m)), zs, z, Me.Bit(b)):
  R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(m), zs, z, Bh.Number(o), m, Me.Bit(b),
    R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), zs, z, c, 127, Bh.Number(o), hc, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(c, 127), Bh.Number(o), Js.number(o, c, co))), {==},
    Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_lt(Bh.Number(o), m), b, h))

def counted(more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +k: U32, +hk: S.Vars.has(zs, Ma.Left(), k), +e: {U32.is_ne(k, 0) == more : Bool}) ->
  J.Runs(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, zs, z, Le.Puts([Te.Counted(more, k)], zs), z):
  match more:
    case True{}:
      Lj.when.yes(Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), zs, z, k, Me.With(U32, zs, Ma.Left(), 0, U32.sub(k, 1)), z, hk, e,
        R.set(o => {o == Fin(Me.With(U32, zs, Ma.Left(), 0, U32.sub(k, 1)), z) : Maybe<&2, Me.St>}, Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End(), 0, 0, zs, z, U32.sub(k, 1), R.bin(Sh.Bin.sub{}, Ma.V(Ma.Left()), Ma.K(1), zs, z, k, 1, U32.sub(k, 1), hk, {==}, {==}), {==}))
    case False{}:
      Lj.when.no(Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), zs, z, k, Me.With(U32, zs, Ma.Run(), 0, 0), z, hk, e, {==})

def on.top(more: Bool, +zs: List<&2, U32>, +nx: U32, +k: U32) -> {Le.Puts([Te.Counted(more, k)], Me.With(U32, zs, Ma.Pc(), 0, nx)) == Le.Puts(New(more, nx, k), zs) : List<&2, U32>}:
  match more:
    case True{}:
      {==}
    case False{}:
      {==}

def end.gi(+o: Bh.Jump, +more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +c: U32, +nx: U32, +k: U32, +r: Le.Room(zs), +hc: S.Vars.has(zs, Ma.Code(), c), +co: Js.Codes(o, c), +hm: S.Vars.has(zs, Ma.Many.var(), 0), +hn: S.Vars.has(zs, Ma.Next(), nx), +hk: S.Vars.has(zs, Ma.Left(), k), +e: {U32.is_ne(k, 0) == more : Bool}) -> J.Runs(Ma.Given(), zs, z, zs, z):
  +ys = {Me.With(U32, zs, Ma.Pc(), 0, nx) : List<&2, U32>}
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +ng = {Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()} : Sh.Code}
  Lj.when.no(Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), ng))), Ma.End(), zs, z, 0, zs, z, hm, {==}, {==})

def end.run(+o: Bh.Jump, +more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +c: U32, +nx: U32, +k: U32, +r: Le.Room(zs), +hc: S.Vars.has(zs, Ma.Code(), c), +co: Js.Codes(o, c), +hm: S.Vars.has(zs, Ma.Many.var(), 0), +hn: S.Vars.has(zs, Ma.Next(), nx), +hk: S.Vars.has(zs, Ma.Left(), k), +e: {U32.is_ne(k, 0) == more : Bool}) -> J.Runs(Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, zs, z, zs, z):
  +ys = {Me.With(U32, zs, Ma.Pc(), 0, nx) : List<&2, U32>}
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +ng = {Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()} : Sh.Code}
  +gi = end.gi(o, more, zs, z, c, nx, k, r, hc, co, hm, hn, hk, e)
  R.if.yes(q => {q == Fin(zs, z) : Maybe<&2, Me.St>}, Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, zs, z, 1, lower(o, zs, z, c, 71, True{}, hc, co, high(o)), {==}, gi)

def end.rk(+o: Bh.Jump, +more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +c: U32, +nx: U32, +k: U32, +r: Le.Room(zs), +hc: S.Vars.has(zs, Ma.Code(), c), +co: Js.Codes(o, c), +hm: S.Vars.has(zs, Ma.Many.var(), 0), +hn: S.Vars.has(zs, Ma.Next(), nx), +hk: S.Vars.has(zs, Ma.Left(), k), +e: {U32.is_ne(k, 0) == more : Bool}) -> J.Runs(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, Me.With(U32, zs, Ma.Pc(), 0, nx), z, Le.Puts([Te.Counted(more, k)], Me.With(U32, zs, Ma.Pc(), 0, nx)), z):
  +ys = {Me.With(U32, zs, Ma.Pc(), 0, nx) : List<&2, U32>}
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +ng = {Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()} : Sh.Code}
  counted(more, ys, z, k, T.sets.stay(zs, ys, [Ma.Pc()], Ma.Left(), k, r, {==}, ([Le.Known{Ma.Pc(), nx}], ({==}, ({==}, {==}))), hk), e)

# LEMMA
def ends(+o: Bh.Jump, +more: Bool, +zs: List<&2, U32>, +z: Mm.Buffers, +c: U32, +nx: U32, +k: U32, +r: Le.Room(zs), +hc: S.Vars.has(zs, Ma.Code(), c), +co: Js.Codes(o, c), +hm: S.Vars.has(zs, Ma.Many.var(), 0), +hn: S.Vars.has(zs, Ma.Next(), nx), +hk: S.Vars.has(zs, Ma.Left(), k), +e: {U32.is_ne(k, 0) == more : Bool}) ->
  J.Runs(Ma.Tested(Ks.Turn.tail()), zs, z, Le.Puts(New(more, nx, k), zs), z):
  +ys = {Me.With(U32, zs, Ma.Pc(), 0, nx) : List<&2, U32>}
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +fin = {Fin(Le.Puts(New(more, nx, k), zs), z) : Maybe<&2, Me.St>}
  +ng = {Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()} : Sh.Code}
  +gi = end.gi(o, more, zs, z, c, nx, k, r, hc, co, hm, hn, hk, e)
  +run = end.run(o, more, zs, z, c, nx, k, r, hc, co, hm, hn, hk, e)
  +rk = end.rk(o, more, zs, z, c, nx, k, r, hc, co, hm, hn, hk, e)
  R.if.no(q => {q == fin : Maybe<&2, Me.St>}, Ks.Tested.e1(), Ks.Tested.b1(), b, Ks.Turn.tail(), 0, 0, zs, z, 0, lower(o, zs, z, c, 6, False{}, hc, co, low(o)), {==},
    R.then(q => {q == fin : Maybe<&2, Me.St>}, Me.Code.run(b, 0, 0, 0, zs, z), Ks.Turn.tail(), 0, 0, zs, z, run,
      R.set(q => {q == fin : Maybe<&2, Me.St>}, Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, 0, 0, zs, z, nx, hn, (%on.top(more, zs, nx, k) : {Me.Code.run(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, 0, 0, 0, ys, z) == Fin(_, z) : Maybe<&2, Me.St>}; rk))))

def sets(more: Bool, +zs: List<&2, U32>, +nx: U32, +k: U32) -> J.Sets(zs, Le.Puts(New(more, nx, k), zs), End.vars()):
  match more:
    case True{}:
      (New(True{}, nx, k), ({==}, ({==}, {==})))
    case False{}:
      (New(False{}, nx, k), ({==}, ({==}, {==})))
