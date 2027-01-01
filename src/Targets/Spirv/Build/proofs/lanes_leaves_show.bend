# The end of Leave, behind its Show
# =================================
#
# Y.Rest of ../../Machine/proofs/leave_text.bend: Show, and then the lane says that it leaves (the link 17 is 4), wishes no memory (At.short is 0), and is done with this dispatch. LEMMA rest: with the end ws, ds of Show, this is the
# end of all: the variables Fin and the buffers Left. LEMMA goes: such an end is there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/sure.bend as Su
import ../../Machine/proofs/leave_text.bend as Y

def Vals() -> Data:
  List<&2, U32>

def E0() -> Su.Env:
  Su.Env{True{}, Nil{}, True{}}

# the lane knows its slice, and v is what it sees
def Here(+two: Nat, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Su.Here(E0(), 0n, two, vs, v)

def Link(+two: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(Sl.Slice.links(two), i))

def Left17(+two: Nat, +ds: Mm.Buffers) -> Mm.Buffers:
  St.Do(ds, 0, Link(two, 17n), 4)

def Left(+two: Nat, +ds: Mm.Buffers) -> Mm.Buffers:
  St.Do(Left17(two, ds), 0, Link(two, 89n), 0)

# the last set first
def Fins(+pc: U32) -> Le.Sets():
  [Le.Known{Ma.Run(), 0}, Le.Known{G.Taken(), 1}, Le.Known{Ma.Many.var(), 0}, Le.Known{Ma.Next(), pc}, Le.Known{G.Join(), 1}]

def Fin(+pc: U32, +ws: Vals()) -> Vals():
  Le.Puts(Fins(pc), ws)

def Sets() -> Sh.Code:
  Ma.Let(G.Join(), G.K(1), Ma.Let(Ma.Next(), G.V(Ma.Pc()), Ma.Let(Ma.Many.var(), G.K(0), Ma.Let(G.Taken(), G.K(1), Ma.Let(Ma.Run(), G.K(0), Ma.End())))))

def Short() -> Sh.Code:
  G.Hold(G.K(G.At.short()), G.K(0), Sets())

def sets.run(+n: U32, +ws: Vals(), +v: Mm.Buffers, +pc: U32, +hp: Ps.Held(ws, Ma.Pc(), pc)) -> {Me.Code.run(Sets(), n, 0, 0, ws, v) == Some{Me.St{Fin(pc, ws), v}} : Maybe<&2, Me.St>}:
  Su.set.of(Ma.Next(), G.V(Ma.Pc()), Ma.Let(Ma.Many.var(), G.K(0), Ma.Let(G.Taken(), G.K(1), Ma.Let(Ma.Run(), G.K(0), Ma.End()))), n, Me.With(U32, ws, G.Join(), 0, 1), v, pc, Ps.held.other(ws, G.Join(), Ma.Pc(), pc, 1, {==}, hp))

# the word i of the links is there
def in.of(+two: Nat, +ws: Vals(), +ds: Mm.Buffers, +i: Nat, o: Su.Own.of(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), 0, ws, ds), +e: {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), 0, ws, ds) == Some{Link(two, i)} : Maybe<&2, U32>}) -> W.In(ds, 0, Link(two, i)):
  (+j, (+ea, hi)) = o
  %K.some.inj(U32, j, Link(two, i), Equal.trans(Maybe<&2, U32>, Some{j}, Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), 0, ws, ds), Some{Link(two, i)}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), 0, ws, ds), Some{j}, ea), e)) : W.In(ds, 0, _)
  hi

def in(+two: Nat, +ws: Vals(), +ds: Mm.Buffers, +i: Nat, +h: Here(two, ws, ds), +o: Su.Yes(Su.Is.own(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), E0())), +e: {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), 0, ws, ds) == Some{Link(two, i)} : Maybe<&2, U32>}) -> W.In(ds, 0, Link(two, i)):
  in.of(two, ws, ds, i, Su.is.own(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), 0, ws, ds, E0(), 0n, two, h, o), e)

def rel(+two: Nat, +ws: Vals(), +ds: Mm.Buffers, h: Here(two, ws, ds)) -> Ps.Held(ws, G.Rel(), Gr.U(Sl.Slice.links(two))):
  (_, ((_, (hr, _)), _)) = h
  hr

def put(+n: U32, +two: Nat, +ws: Vals(), +ds: Mm.Buffers, +i: Nat, +x: U32, +d: Sh.Code, +h: Here(two, ws, ds), +o: Su.Yes(Su.Is.own(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), E0()))) ->
  K.P2({Me.Code.run(G.Hold(G.K(Gr.U(i)), G.K(x), d), n, 0, 0, ws, ds) == Me.Code.run(d, n, 0, 0, ws, St.Do(ds, 0, Link(two, i), x)) : Maybe<&2, Me.St>}, Here(two, ws, St.Do(ds, 0, Link(two, i), x))):
  +hi = in(two, ws, ds, i, h, o, Pr.link(ws, ds, 0, two, i, rel(two, ws, ds, h)))
  (Su.put.of(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), G.K(x), d, n, ws, ds, Link(two, i), x, Pr.link(ws, ds, n, two, i, rel(two, ws, ds, h)), {==}, hi), Su.here.do(E0(), 0n, two, ws, ds, Link(two, i), x, h, hi))

def Gone(+n: U32, +two: Nat, +c: Sh.Code, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +pc: U32) -> Data:
  K.P2({Me.Code.run(c, n, 0, 0, vs, v) == Some{Me.St{Fin(pc, ws), Left(two, ds)}} : Maybe<&2, Me.St>}, Here(two, ws, Left(two, ds)))

def Step(+n: U32, +two: Nat, +c: Sh.Code, +d: Sh.Code, +ws: Vals(), +ds: Mm.Buffers, +es: Mm.Buffers) -> Data:
  K.P2({Me.Code.run(c, n, 0, 0, ws, ds) == Me.Code.run(d, n, 0, 0, ws, es) : Maybe<&2, Me.St>}, Here(two, ws, es))

def ends.two(+n: U32, +two: Nat, +ws: Vals(), +ds: Mm.Buffers, +pc: U32, +hp: Ps.Held(ws, Ma.Pc(), pc), +e1: {Me.Code.run(Y.Ends(), n, 0, 0, ws, ds) == Me.Code.run(Short(), n, 0, 0, ws, Left17(two, ds)) : Maybe<&2, Me.St>}, s: Step(n, two, Short(), Sets(), ws, Left17(two, ds), Left(two, ds))) -> Gone(n, two, Y.Ends(), ws, ds, ws, ds, pc):
  (+e2, h2) = s
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Y.Ends(), n, 0, 0, ws, ds), Me.Code.run(Short(), n, 0, 0, ws, Left17(two, ds)), Some{Me.St{Fin(pc, ws), Left(two, ds)}}, e1,
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Short(), n, 0, 0, ws, Left17(two, ds)), Me.Code.run(Sets(), n, 0, 0, ws, Left(two, ds)), Some{Me.St{Fin(pc, ws), Left(two, ds)}}, e2, sets.run(n, ws, Left(two, ds), pc, hp))), h2)

def ends.one(+n: U32, +two: Nat, +ws: Vals(), +ds: Mm.Buffers, +pc: U32, +hp: Ps.Held(ws, Ma.Pc(), pc), s: Step(n, two, Y.Ends(), Short(), ws, ds, Left17(two, ds))) -> Gone(n, two, Y.Ends(), ws, ds, ws, ds, pc):
  (+e1, +h1) = s
  ends.two(n, two, ws, ds, pc, hp, e1, put(n, two, ws, Left17(two, ds), 89n, 0, Sets(), h1, {==}))

def ends(+n: U32, +two: Nat, +ws: Vals(), +ds: Mm.Buffers, +pc: U32, +hp: Ps.Held(ws, Ma.Pc(), pc), +h: Here(two, ws, ds)) -> Gone(n, two, Y.Ends(), ws, ds, ws, ds, pc):
  ends.one(n, two, ws, ds, pc, hp, put(n, two, ws, ds, 17n, 4, Short(), h, {==}))

def rest.of(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +pc: U32, +e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, g: Gone(n, two, Y.Ends(), ws, ds, ws, ds, pc)) -> Gone(n, two, Y.Rest(), vs, v, ws, ds, pc):
  (f, k) = g
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Y.Rest(), n, 0, 0, vs, v), Me.Code.run(Y.Ends(), n, 0, 0, ws, ds), Some{Me.St{Fin(pc, ws), Left(two, ds)}}, Le.seq(G.Show(), Y.Ends(), n, vs, v, ws, ds, e), f), k)

# LEMMA
def rest(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +pc: U32, +e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hp: Ps.Held(ws, Ma.Pc(), pc), +h: Here(two, ws, ds)) -> Gone(n, two, Y.Rest(), vs, v, ws, ds, pc):
  rest.of(n, two, vs, v, ws, ds, pc, e, ends(n, two, ws, ds, pc, hp, h))

# what Show leaves of the variables ks and of the word of w
def Shown(+n: U32, +two: Nat, +w: Su.Mode, +ks: Vals(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  Su.Runs(G.Show(), n, E0(), 0n, two, w, ks, vs, v)

def goes.of(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +pc: U32, +hp: Ps.Held(vs, Ma.Pc(), pc), r: Shown(n, two, Su.Free{}, [Ma.Pc()], vs, v)) ->
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2(K.P2({Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, Here(two, ws, ds)), Gone(n, two, Y.Rest(), vs, v, ws, ds, pc))>>:
  (+ws, (+ds, (+e, (+h, ((+s, _), _))))) = r
  (ws, (ds, ((e, h), rest(n, two, vs, v, ws, ds, pc, e, Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Pc(), 0), Me.At(U32, vs, Ma.Pc(), 0), Some{pc}, s, hp), h))))

# LEMMA
def goes(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +pc: U32, +hp: Ps.Held(vs, Ma.Pc(), pc), +h: Here(two, vs, v)) ->
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2(K.P2({Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, Here(two, ws, ds)), Gone(n, two, Y.Rest(), vs, v, ws, ds, pc))>>:
  goes.of(n, two, vs, v, pc, hp, Su.calm(G.Show(), n, E0(), 0n, two, Su.Free{}, [Ma.Pc()], vs, v, h, Unit{}, {==}))
