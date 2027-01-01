# The run of the rest of Enter
# ============================
#
# After Fresh and Clean: what Rest of ./lanes_enter.bend does, for any values. rl: where the links of the slice are; tw: the words of the two frames of a depth; b: the address of the record; p: where the
# watched frame goes; fp and al: the two frames of the depth 1; t: the first local; at: the place of the function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../shared/word.bend as Wt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_enter.bend as E

def Us(+rl: U32, +tw: U32, +l: U32, +h: U32) -> Le.Sets():
  [Le.Known{G.Rel(), rl}, Le.Known{Ma.Two(), tw}, Le.Known{G.GL(), l}, Le.Known{G.GH(), h}]

# Control
# -------

def Us.a(+rl: U32, +tw: U32, +l: U32, +h: U32) -> Le.Sets():
  Con{Le.Known{G.Ready(), 0}, Con{Le.Known{G.Ripe(), 1}, Con{Le.Known{G.Fc(), 1}, Con{Le.Known{G.Ent(), 1}, Us(rl, tw, l, h)}}}}

def Cs.a(+rl: U32, +b: U32) -> St.Stores():
  [St.Store{0, U32.add(rl, 65), 3}, St.Store{0, U32.add(rl, 64), b}, St.Store{0, U32.add(rl, 17), 1}]

def Code.c() -> Sh.Code:
  Ma.Let(Ma.Sp(), G.K(1), Ma.Let(G.Join(), G.K(1), Ma.Let(Ma.Fp(), Ma.Deep(G.K(1)), Ma.Let(Ma.Alt(), Ma.Add(G.V(Ma.Fp()), Ma.Shr(G.V(Ma.Two()), 1)), E.Locals()))))

def Code.b() -> Sh.Code:
  G.Root.put(G.K(0), G.V(G.GL()), G.V(G.GH()), Code.c())

def own.get(+rl: U32, +b: U32, +v: Mm.Buffers, h: {Me.Read(v, 0, U32.add(rl, G.At.own())) == Some{b} : Maybe<&2, U32>}) -> {St.Get([St.Store{0, U32.add(rl, 17), 1}], v, 0, U32.add(rl, G.At.own())) == Some{b} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(U32.add(rl, 17), U32.add(rl, G.At.own())), False{}, T.far(rl, 17, G.At.own(), {==})) : {Bool.pick(Maybe<&2, U32>, _, Some{1}, Me.Read(v, 0, U32.add(rl, G.At.own()))) == Some{b} : Maybe<&2, U32>}
  h

def control(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +tw: U32, +l: U32, +h: U32, +b: U32, +e: R.End(), +r: Le.Room(vs), +ho: {Me.Read(v, 0, U32.add(rl, G.At.own())) == Some{b} : Maybe<&2, U32>}, +i1: W.In(v, 0, U32.add(rl, 17)), +i2: W.In(v, 0, U32.add(rl, 64)), +i3: W.In(v, 0, U32.add(rl, 65)),
  next: T.Go(Code.b(), Us.a(rl, tw, l, h), vs, Cs.a(rl, b), v, e)) -> T.Go(E.Rest(), Us(rl, tw, l, h), vs, Nil{}, v, e):
  +u0 = {Us(rl, tw, l, h) : Le.Sets()}
  +u1 = {Con{Le.Known{G.Ent(), 1}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.Fc(), 1}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.Ripe(), 1}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{G.Ready(), 0}, u3} : Le.Sets()}
  +c1 = {[St.Store{0, U32.add(rl, 17), 1}] : St.Stores()}
  +c2 = {Con{St.Store{0, U32.add(rl, 64), b}, c1} : St.Stores()}
  +d6 = {G.Hold(G.K(65), G.K(3), Code.b()) : Sh.Code}
  +d5 = {G.Hold(G.K(64), G.M(G.K(G.At.own())), d6) : Sh.Code}
  +d4 = {Ma.Let(G.Ready(), G.K(0), d5) : Sh.Code}
  +d3 = {Ma.Let(G.Ripe(), G.K(1), d4) : Sh.Code}
  +d2 = {Ma.Let(G.Fc(), G.K(1), d3) : Sh.Code}
  T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(17)), G.K(1), Ma.Let(G.Ent(), G.K(1), d2), u0, vs, Nil{}, v, U32.add(rl, 17), 1, e, r, {==}, Unit{}, {==}, {==}, i1,
  T.go.set(G.Ent(), G.K(1), d2, u0, vs, c1, v, 1, e, r, {==}, (i1, Unit{}), {==},
  T.go.set(G.Fc(), G.K(1), d3, u1, vs, c1, v, 1, e, r, {==}, (i1, Unit{}), {==},
  T.go.set(G.Ripe(), G.K(1), d4, u2, vs, c1, v, 1, e, r, {==}, (i1, Unit{}), {==},
  T.go.set(G.Ready(), G.K(0), d5, u3, vs, c1, v, 0, e, r, {==}, (i1, Unit{}), {==},
  T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(64)), G.M(G.K(G.At.own())), d6, u4, vs, c1, v, U32.add(rl, 64), b, e, r, {==}, (i1, Unit{}), {==}, T.ev.at(0, Ma.Add(G.V(G.Rel()), G.K(G.At.own())), u4, vs, c1, v, U32.add(rl, G.At.own()), b, {==}, own.get(rl, b, v, ho)), i2,
  T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(65)), G.K(3), Code.b(), u4, vs, c2, v, U32.add(rl, 65), 3, e, r, {==}, (i2, (i1, Unit{})), {==}, {==}, i3, next)))))))

# The watched frame
# -----------------

def Us.b(+rl: U32, +tw: U32, +l: U32, +h: U32, +p: U32) -> Le.Sets():
  Con{Le.Known{G.U0(), p}, Us.a(rl, tw, l, h)}

# rg: the register that says where the memory of the lane starts, the word bs of the buffer of the cells
def frame(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +tw: U32, +l: U32, +h: U32, +p: U32, +rg: U32, +bs: U32, +e: R.End(), +r: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{rg} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(rg, bs), ep: {Nr.At.root(bs, 0) == p : U32}, +i1: W.In(v, 1, p), +i2: W.In(v, 1, U32.add(p, 1)),
  next: T.Go(Code.c(), Us.b(rl, tw, l, h, p), vs, Nr.Cs2(l, h, p), v, e)) -> T.Go(Code.b(), Us.a(rl, tw, l, h), vs, Nil{}, v, e):
  +u0 = {Us.a(rl, tw, l, h) : Le.Sets()}
  +u1 = {Us.b(rl, tw, l, h, p) : Le.Sets()}
  +c2 = {Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), Code.c()) : Sh.Code}
  T.go.set(G.U0(), G.Root(G.K(0)), Ma.Put(1, G.V(G.U0()), G.V(G.GL()), c2), u0, vs, Nil{}, v, p, e, r, {==}, Unit{}, (%ep : T.Ev(G.Root(G.K(0)), u0, vs, Nil{}, v, _); Nr.root(G.K(0), u0, vs, Nil{}, v, rg, bs, 0, hr, hb, {==})),
  T.go.put(1, G.V(G.U0()), G.V(G.GL()), c2, u1, vs, Nil{}, v, p, l, e, r, {==}, Unit{}, {==}, {==}, i1,
  T.go.put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), Code.c(), u1, vs, [St.Store{1, p, l}], v, U32.add(p, 1), h, e, r, {==}, (i1, Unit{}), {==}, {==}, i2, next)))

# The locals
# ----------

def Us.c(+rl: U32, +tw: U32, +l: U32, +h: U32, +p: U32, +fp: U32, +al: U32, +t: U32, +at: U32) -> Le.Sets():
  Con{Le.Known{Ma.Acc(), 4294967295}, Con{Le.Known{Ma.Pc(), U32.add(at, 1)}, Con{Le.Known{G.T2(), t}, Con{Le.Known{Ma.Alt(), al}, Con{Le.Known{Ma.Fp(), fp}, Con{Le.Known{G.Join(), 1}, Con{Le.Known{Ma.Sp(), 1}, Us.b(rl, tw, l, h, p)}}}}}}}

def Cs.c(+t: U32, +l: U32, +h: U32) -> St.Stores():
  [St.Store{0, U32.add(t, 3), h}, St.Store{0, U32.add(t, 2), l}, St.Store{0, U32.add(t, 1), Wt.High(Wt.Kind.opq(), 0)}, St.Store{0, t, 0}]

def End.c(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +tw: U32, +l: U32, +h: U32, +p: U32, +fp: U32, +al: U32, +t: U32, +at: U32) -> R.End():
  Some{Me.St{Le.Puts(Us.c(rl, tw, l, h, p, fp, al, t, at), vs), St.After(Cs.c(t, l, h), v)}}

def locals(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +tw: U32, +l: U32, +h: U32, +p: U32, +fp: U32, +al: U32, +t: U32, +at: U32, +tp: U32, +r: Le.Room(vs), ef: {U32.add(64, U32.mul(1, tw)) == fp : U32}, ew: {Me.Bin.eval(Sh.Bin.shr{}, tw, 1) == Some{tp} : Maybe<&2, U32>}, ea: {U32.add(fp, tp) == al : U32}, et: {O.Left(fp, 1n) == t : U32},
  +hp: {Me.Read(v, 1, U32.shrn(l, 2n)) == Some{at} : Maybe<&2, U32>}, +i0: W.In(v, 0, t), +i1: W.In(v, 0, U32.add(t, 1)), +i2: W.In(v, 0, U32.add(t, 2)), +i3: W.In(v, 0, U32.add(t, 3))) ->
  T.Go(Code.c(), Us.b(rl, tw, l, h, p), vs, Nil{}, v, End.c(vs, v, rl, tw, l, h, p, fp, al, t, at)):
  +e = {End.c(vs, v, rl, tw, l, h, p, fp, al, t, at) : R.End()}
  +u0 = {Us.b(rl, tw, l, h, p) : Le.Sets()}
  +u1 = {Con{Le.Known{Ma.Sp(), 1}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.Join(), 1}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{Ma.Fp(), fp}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{Ma.Alt(), al}, u3} : Le.Sets()}
  +u5 = {Con{Le.Known{G.T2(), t}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{Ma.Pc(), U32.add(at, 1)}, u5} : Le.Sets()}
  +c1 = {[St.Store{0, t, 0}] : St.Stores()}
  +c2 = {Con{St.Store{0, U32.add(t, 1), Wt.High(Wt.Kind.opq(), 0)}, c1} : St.Stores()}
  +c3 = {Con{St.Store{0, U32.add(t, 2), l}, c2} : St.Stores()}
  +c4 = {Cs.c(t, l, h) : St.Stores()}
  +t2 = {(i1, (i0, Unit{})) : St.There(c2, v)}
  +t3 = {(i2, t2) : St.There(c3, v)}
  +t4 = {(i3, t3) : St.There(c4, v)}
  +dz = {Ma.Let(Ma.Acc(), G.None32(), Ma.End()) : Sh.Code}
  +d5 = {Ma.Let(Ma.Pc(), Ma.Add(Sh.Exp.at{1, Ma.Shr(G.V(G.GL()), 2)}, G.K(1)), dz) : Sh.Code}
  +d4 = {Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(3)), G.V(G.GH()), d5) : Sh.Code}
  +d3 = {Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(2)), G.V(G.GL()), d4) : Sh.Code}
  +d2 = {Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(1)), G.K(Wt.High(Wt.Kind.opq(), 0)), d3) : Sh.Code}
  +da = {Ma.Let(Ma.Alt(), Ma.Add(G.V(Ma.Fp()), Ma.Shr(G.V(Ma.Two()), 1)), E.Locals()) : Sh.Code}
  T.go.set(Ma.Sp(), G.K(1), Ma.Let(G.Join(), G.K(1), Ma.Let(Ma.Fp(), Ma.Deep(G.K(1)), da)), u0, vs, Nil{}, v, 1, e, r, {==}, Unit{}, {==},
  T.go.set(G.Join(), G.K(1), Ma.Let(Ma.Fp(), Ma.Deep(G.K(1)), da), u1, vs, Nil{}, v, 1, e, r, {==}, Unit{}, {==},
  T.go.set(Ma.Fp(), Ma.Deep(G.K(1)), da, u2, vs, Nil{}, v, fp, e, r, {==}, Unit{}, (%ef : T.Ev(Ma.Deep(G.K(1)), u2, vs, Nil{}, v, _); {==}),
  T.go.set(Ma.Alt(), Ma.Add(G.V(Ma.Fp()), Ma.Shr(G.V(Ma.Two()), 1)), E.Locals(), u3, vs, Nil{}, v, al, e, r, {==}, Unit{},
    (%ea : T.Ev(Ma.Add(G.V(Ma.Fp()), Ma.Shr(G.V(Ma.Two()), 1)), u3, vs, Nil{}, v, _); T.ev.op(Sh.Bin.add{}, G.V(Ma.Fp()), Ma.Shr(G.V(Ma.Two()), 1), u3, vs, Nil{}, v, fp, tp, U32.add(fp, tp), {==}, T.ev.op(Sh.Bin.shr{}, G.V(Ma.Two()), G.K(1), u3, vs, Nil{}, v, tw, 1, tp, {==}, {==}, ew), {==})),
  T.go.set(G.T2(), Ma.Shl(G.V(Ma.Fp()), 1), Ma.Put(0, G.V(G.T2()), G.K(0), d2), u4, vs, Nil{}, v, t, e, r, {==}, Unit{}, (%et : T.Ev(Ma.Shl(G.V(Ma.Fp()), 1), u4, vs, Nil{}, v, _); T.ev.op(Sh.Bin.shl{}, G.V(Ma.Fp()), G.K(1), u4, vs, Nil{}, v, fp, 1, O.Left(fp, 1n), {==}, {==}, Wo.shl(fp, 1))),
  T.go.put(0, G.V(G.T2()), G.K(0), d2, u5, vs, Nil{}, v, t, 0, e, r, {==}, Unit{}, {==}, {==}, i0,
  T.go.put(0, Ma.Add(G.V(G.T2()), G.K(1)), G.K(Wt.High(Wt.Kind.opq(), 0)), d3, u5, vs, c1, v, U32.add(t, 1), Wt.High(Wt.Kind.opq(), 0), e, r, {==}, (i0, Unit{}), {==}, {==}, i1,
  T.go.put(0, Ma.Add(G.V(G.T2()), G.K(2)), G.V(G.GL()), d4, u5, vs, c2, v, U32.add(t, 2), l, e, r, {==}, t2, {==}, {==}, i2,
  T.go.put(0, Ma.Add(G.V(G.T2()), G.K(3)), G.V(G.GH()), d5, u5, vs, c3, v, U32.add(t, 3), h, e, r, {==}, t3, {==}, {==}, i3,
  T.go.set(Ma.Pc(), Ma.Add(Sh.Exp.at{1, Ma.Shr(G.V(G.GL()), 2)}, G.K(1)), dz, u5, vs, c4, v, U32.add(at, 1), e, r, {==}, t4,
    T.ev.op(Sh.Bin.add{}, Sh.Exp.at{1, Ma.Shr(G.V(G.GL()), 2)}, G.K(1), u5, vs, c4, v, at, 1, U32.add(at, 1), T.ev.at(1, Ma.Shr(G.V(G.GL()), 2), u5, vs, c4, v, U32.shrn(l, 2n), at, T.ev.op(Sh.Bin.shr{}, G.V(G.GL()), G.K(2), u5, vs, c4, v, l, 2, U32.shrn(l, 2n), {==}, {==}, T.shr(l)), hp), {==}, {==}),
  T.go.set(Ma.Acc(), G.None32(), Ma.End(), u6, vs, c4, v, 4294967295, e, r, {==}, t4, {==}, {==})))))))))))
