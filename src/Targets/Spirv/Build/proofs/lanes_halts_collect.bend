# The end of Halt: the lane goes to the collection
# ================================================
#
# Collect of ../../Machine/group.bend writes two words behind the words of the call, 0 and the place of the function, and the next place is that of the collection for a function with so many words. Here on known words, with the steps of ./lanes_steps_known.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps_known.bend as Kn

def Vs() -> Data:
  List<&2, U32>

def F() -> Sh.Exp:
  Ma.V(G.KF())

def Code() -> Sh.Code:
  G.Collect(F(), Sh.Exp.at{3, F()})

# a: the first of the four words behind the call
def Puts(+a: U32, +f: U32) -> St.Stores():
  [St.Store{0, U32.add(a, 3), 1920}, St.Store{0, U32.add(a, 2), f}, St.Store{0, U32.add(a, 1), 0}, St.Store{0, a, 0}]

def Sets(+a: U32, +k: U32, +i: U32) -> Le.Sets():
  [Le.Known{Ma.Next(), U32.add(i, 1)}, Le.Known{G.U0(), a}, Le.Known{G.T2(), k}]

# the function f takes k words, the frame of the call is at p, and i is the word of the collection for it
def Known(+vs: Vs(), +bs: Mm.Buffers, +f: U32, +k: U32, +p: U32, +a: U32, +tb: U32, +i: U32) -> Data:
  Gc.And(Gc.And({Me.At(U32, vs, G.KF(), 0) == Some{f} : Maybe<&2, U32>}, {Me.At(U32, vs, Ma.Fp(), 0) == Some{p} : Maybe<&2, U32>}), Gc.And(Gc.And({Me.Read(bs, 3, f) == Some{k} : Maybe<&2, U32>}, {U32.is_lt(k, 41) == True{} : Bool}), Gc.And({Me.Bin.eval(Sh.Bin.shl{}, U32.add(p, k), 1) == Some{a} : Maybe<&2, U32>},
    Gc.And(Gc.And({Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>}, {Me.Read(bs, 3, U32.add(tb, U32.add(k, 1))) == Some{i} : Maybe<&2, U32>}), Gc.And(W.In(bs, 0, a), Gc.And(W.In(bs, 0, U32.add(a, 1)), Gc.And(W.In(bs, 0, U32.add(a, 2)), W.In(bs, 0, U32.add(a, 3)))))))))

def End(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: U32, +k: U32, +a: U32, +i: U32) -> Kn.At:
  Kn.At{n, Sets(a, k, i), vs, Puts(a, f), bs}

def one.if(b: Bool, h: {b == True{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} h0:
      h0

# LEMMA
def runs(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +f: U32, +k: U32, +p: U32, +a: U32, +tb: U32, +i: U32, +rm: Le.Room(vs), h: Known(vs, bs, f, k, p, a, tb, i)) -> Kn.Does(Code(), Kn.At{n, Nil{}, vs, Nil{}, bs}, End(n, vs, bs, f, k, a, i)):
  ((+hf, +hp), ((+hk, +lt), (+ha, ((+h1, +h2), (+i0, (+i1, (+i2, +i3))))))) = h
  +t2 = {Le.Known{G.T2(), k} : Le.Known}
  +u0 = {Le.Known{G.U0(), a} : Le.Known}
  +s0 = {St.Store{0, a, 0} : St.Store}
  +s1 = {St.Store{0, U32.add(a, 1), 0} : St.Store}
  +s2 = {St.Store{0, U32.add(a, 2), f} : St.Store}
  +s3 = {St.Store{0, U32.add(a, 3), 1920} : St.Store}
  +c0 = {Kn.At{n, Nil{}, vs, Nil{}, bs} : Kn.At}
  +c1 = {Kn.At{n, [t2], vs, Nil{}, bs} : Kn.At}
  +c2 = {Kn.At{n, [u0, t2], vs, Nil{}, bs} : Kn.At}
  +c3 = {Kn.At{n, [u0, t2], vs, [s0], bs} : Kn.At}
  +c4 = {Kn.At{n, [u0, t2], vs, [s1, s0], bs} : Kn.At}
  +c5 = {Kn.At{n, [u0, t2], vs, [s2, s1, s0], bs} : Kn.At}
  +c6 = {Kn.At{n, [u0, t2], vs, [s3, s2, s1, s0], bs} : Kn.At}
  +z = End(n, vs, bs, f, k, a, i)
  +x = Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, Ma.K(1)}, Ma.Add(Ma.V(G.T2()), Ma.K(1)))}, Ma.K(1))
  +d6 = Ma.Let(Ma.Next(), x, Ma.End())
  +d5 = Ma.Put(0, Ma.Add(Ma.V(G.U0()), Ma.K(3)), Ma.K(1920), d6)
  +d4 = Ma.Put(0, Ma.Add(Ma.V(G.U0()), Ma.K(2)), F(), d5)
  +d3 = Ma.Put(0, Ma.Add(Ma.V(G.U0()), Ma.K(1)), Ma.K(0), d4)
  +d2 = Ma.Put(0, Ma.V(G.U0()), Ma.K(0), d3)
  +e = Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(G.T2())), 1)
  +g0 = {(rm, ({==}, Unit{})) : Kn.Fine(c1)}
  +g2 = {(rm, ({==}, (i0, Unit{}))) : Kn.Fine(c3)}
  +g3 = {(rm, ({==}, (i1, (i0, Unit{})))) : Kn.Fine(c4)}
  +g4 = {(rm, ({==}, (i2, (i1, (i0, Unit{}))))) : Kn.Fine(c5)}
  Kn.set(c0, G.T2(), Sh.Exp.at{3, F()}, G.When(Ma.Lt(Ma.V(G.T2()), Ma.K(41)), Ma.Let(G.U0(), e, d2)), k, z, (rm, ({==}, Unit{})), Kn.at(c0, 3, F(), f, k, hf, hk),
    Kn.ask(True{}, Ma.Lt(Ma.V(G.T2()), Ma.K(41)), Ma.Let(G.U0(), e, d2), Ma.End(), c1, Me.Bit(U32.is_lt(k, 41)), z, g0, Kn.op(c1, Sh.Bin.lt{}, Ma.V(G.T2()), Ma.K(41), k, 41, Me.Bit(U32.is_lt(k, 41)), {==}, {==}, {==}), one.if(U32.is_lt(k, 41), lt),
      Kn.set(c1, G.U0(), e, d2, a, z, g0, Kn.op(c1, Sh.Bin.shl{}, Ma.Add(Ma.V(Ma.Fp()), Ma.V(G.T2())), Ma.K(1), U32.add(p, k), 1, a, Kn.op(c1, Sh.Bin.add{}, Ma.V(Ma.Fp()), Ma.V(G.T2()), p, k, U32.add(p, k), hp, {==}, {==}), {==}, ha),
        Kn.put(c2, 0, Ma.V(G.U0()), Ma.K(0), d3, a, 0, z, (rm, ({==}, Unit{})), {==}, {==}, i0,
          Kn.put(c3, 0, Ma.Add(Ma.V(G.U0()), Ma.K(1)), Ma.K(0), d4, U32.add(a, 1), 0, z, g2, Kn.op(c3, Sh.Bin.add{}, Ma.V(G.U0()), Ma.K(1), a, 1, U32.add(a, 1), {==}, {==}, {==}), {==}, i1,
            Kn.put(c4, 0, Ma.Add(Ma.V(G.U0()), Ma.K(2)), F(), d5, U32.add(a, 2), f, z, g3, Kn.op(c4, Sh.Bin.add{}, Ma.V(G.U0()), Ma.K(2), a, 2, U32.add(a, 2), {==}, {==}, {==}), hf, i2,
              Kn.put(c5, 0, Ma.Add(Ma.V(G.U0()), Ma.K(3)), Ma.K(1920), d6, U32.add(a, 3), 1920, z, g4, Kn.op(c5, Sh.Bin.add{}, Ma.V(G.U0()), Ma.K(3), a, 3, U32.add(a, 3), {==}, {==}, {==}), {==}, i3,
                Kn.set(c6, Ma.Next(), x, Ma.End(), U32.add(i, 1), z, (rm, ({==}, (i3, (i2, (i1, (i0, Unit{})))))),
                  Kn.op(c6, Sh.Bin.add{}, Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, Ma.K(1)}, Ma.Add(Ma.V(G.T2()), Ma.K(1)))}, Ma.K(1), i, 1, U32.add(i, 1),
                    Kn.at(c6, 3, Ma.Add(Sh.Exp.at{3, Ma.K(1)}, Ma.Add(Ma.V(G.T2()), Ma.K(1))), U32.add(tb, U32.add(k, 1)), i, Kn.op(c6, Sh.Bin.add{}, Sh.Exp.at{3, Ma.K(1)}, Ma.Add(Ma.V(G.T2()), Ma.K(1)), tb, U32.add(k, 1), U32.add(tb, U32.add(k, 1)), Kn.at(c6, 3, Ma.K(1), 1, tb, {==}, h1),
                      Kn.op(c6, Sh.Bin.add{}, Ma.V(G.T2()), Ma.K(1), k, 1, U32.add(k, 1), {==}, {==}, {==}), {==}), h2), {==}, {==}),
                  Kn.end(z)))))))))
