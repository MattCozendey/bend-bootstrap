# A lane that saves what it has loaded changes the word of its results only
# =========================================================================
#
# v: what the lane sees before the save, vs: its variables. When each word that the save writes, but that of the results, is the one that stands there, the slice after the save is that of before but for this word (Sim of
# ./lanes_ready_slice.bend). LEMMA sim.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ./lanes_known_on.bend as Ko
import ./lanes_next_call.bend as Nx
import ./lanes_ready_slice.bend as R
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_still.bend as Q

# Writes of what is there
# -----------------------

# each write is at another place, or it writes the word of v
def Idle(cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+c, +j, +x}, rest}:
      Gc.And(Gc.Alt({St.Same(c, j, b, i) == False{} : Bool}, {Me.Read(v, c, j) == Some{x} : Maybe<&2, U32>}), Idle(rest, v, b, i))

def one(z: Bool, +v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +b: U32, +i: U32, +m: Maybe<&2, U32>, +e: {St.Same(c, j, b, i) == z : Bool}, h: Gc.Alt({St.Same(c, j, b, i) == False{} : Bool}, {Me.Read(v, c, j) == Some{x} : Maybe<&2, U32>}), +g: {m == Me.Read(v, b, i) : Maybe<&2, U32>}) -> {Bool.pick(Maybe<&2, U32>, z, Some{x}, m) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  match z h:
    case False{} _:
      g
    case True{} Inl{+a}:
      K.ff({Some{x} == Me.Read(v, b, i) : Maybe<&2, U32>}, Equal.trans(Bool, False{}, St.Same(c, j, b, i), True{}, Equal.sym(Bool, St.Same(c, j, b, i), False{}, a), e))
    case True{} Inr{+a}:
      %No.eq.of(c, b, K.and.l(U32.is_eq(c, b), U32.is_eq(j, i), e)) : {Some{x} == Me.Read(v, _, i) : Maybe<&2, U32>}
      %No.eq.of(j, i, K.and.r(U32.is_eq(c, b), U32.is_eq(j, i), e)) : {Some{x} == Me.Read(v, c, _) : Maybe<&2, U32>}
      Equal.sym(Maybe<&2, U32>, Me.Read(v, c, j), Some{x}, a)

def get(cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, h: Idle(cs, v, b, i)) -> {St.Get(cs, v, b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest} Tuple{a, +t}:
      one(St.Same(c, j, b, i), v, c, j, x, b, i, St.Get(rest, v, b, i), {==}, a, get(rest, v, b, i, t))

def kept(+cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, t: St.There(cs, v), h: Idle(cs, v, b, i)) -> {Me.Read(St.After(cs, v), b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), b, i), St.Get(cs, v, b, i), Me.Read(v, b, i), St.get(cs, v, b, i, t), get(cs, v, b, i, h))

# The save
# --------

# the words of v are those that the save writes. The links in the order of the save
def Stands(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 44, So.Fc.on(two, vs, v)), Gc.And(S.Link.is(v, two, 21, T.D(vs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(vs, G.Ent())), S.Link.is(v, two, 45, T.D(vs, G.Ripe()))))),
    Gc.And(S.Control.is(v, 10, T.D(vs, Ma.Acc())), Gc.And(S.Control.is(v, 9, T.D(vs, Ma.Sp())), Gc.And(S.Control.is(v, 8, T.D(vs, Ma.Alt())), Gc.And(S.Control.is(v, 7, T.D(vs, Ma.Fp())), S.Control.is(v, 6, T.D(vs, Ma.Pc())))))))

def sizes(+two: Nat, +p: Nat, +f: Fn.Fits(Ko.Size(two)), +h: Gc.Le(p, Ko.Size(two))) -> Fn.Fits(p):
  N.fits.le(Nu.n32(), p, Ko.Size(two), h, f)

def not.link(+lk: Nat, +p: Nat, +e: {Nat.add(lk, 103n) == p : Nat}, nl: {R.Is.loose(lk, p) == False{} : Bool}) -> {True{} == False{} : Bool}:
  %K.sub.add(lk, 103n) : {R.Is.link(_) == False{} : Bool}
  %Equal.sym(Nat, Nat.add(lk, 103n), p, e) : {R.Is.link(Nat.sub(_, lk)) == False{} : Bool}
  nl

def away(z: Bool, +two: Nat, +p: Nat, +f: Fn.Fits(Ko.Size(two)), +hp: Gc.Le(p, Ko.Size(two)), +nl: {R.Is.loose(So.Lk(two), p) == False{} : Bool}, +e: {U32.is_eq(Gr.U(Nat.add(So.Lk(two), 103n)), Gr.U(p)) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +lk = So.Lk(two)
      +q = Nat.add(lk, 103n)
      +hq = {(%K.add.comm(103n, lk) : Gc.Le(_, Ko.Size(two)); K.le.right(25n, lk)) : Gc.Le(q, Ko.Size(two))}
      not.link(lk, p, Equal.trans(Nat, q, U32.to_nat(Gr.U(q)), p, Equal.sym(Nat, U32.to_nat(Gr.U(q)), q, Pc.to.u(q, sizes(two, q, f, hq))), Equal.trans(Nat, U32.to_nat(Gr.U(q)), U32.to_nat(Gr.U(p)), p, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(q), Gr.U(p), No.eq.of(Gr.U(q), Gr.U(p), e)), Pc.to.u(p, sizes(two, p, f, hp)))), nl)

def not.spec(+lk: Nat, +p: Nat, +e: {Nat.add(lk, 22n) == p : Nat}, nl: {R.Is.loose(lk, p) == False{} : Bool}) -> {True{} == False{} : Bool}:
  %K.sub.add(lk, 22n) : {R.Is.link(_) == False{} : Bool}
  %Equal.sym(Nat, Nat.add(lk, 22n), p, e) : {R.Is.link(Nat.sub(_, lk)) == False{} : Bool}
  nl

def spec(z: Bool, +two: Nat, +p: Nat, +f: Fn.Fits(Ko.Size(two)), +hp: Gc.Le(p, Ko.Size(two)), +nl: {R.Is.loose(So.Lk(two), p) == False{} : Bool}, +e: {U32.is_eq(Gr.U(Nat.add(So.Lk(two), 22n)), Gr.U(p)) == z : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +lk = So.Lk(two)
      +q = Nat.add(lk, 22n)
      +hq = {(%K.add.comm(22n, lk) : Gc.Le(_, Ko.Size(two)); K.le.trans(Nat.add(22n, lk), Nat.add(128n, lk), Ko.Size(two), K.le.right(106n, Nat.add(22n, lk)), K.le.refl(Nat.add(128n, lk)))) : Gc.Le(q, Ko.Size(two))}
      not.spec(lk, p, Equal.trans(Nat, q, U32.to_nat(Gr.U(q)), p, Equal.sym(Nat, U32.to_nat(Gr.U(q)), q, Pc.to.u(q, sizes(two, q, f, hq))), Equal.trans(Nat, U32.to_nat(Gr.U(q)), U32.to_nat(Gr.U(p)), p, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(q), Gr.U(p), No.eq.of(Gr.U(q), Gr.U(p), e)), Pc.to.u(p, sizes(two, p, f, hp)))), nl)

def idle(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +p: Nat, +a: {U32.is_eq(U32.add(Ko.Rel(two), 103), Gr.U(p)) == False{} : Bool}, +a2: {U32.is_eq(U32.add(Ko.Rel(two), 22), Gr.U(p)) == False{} : Bool}, h: Stands(two, vs, v)) -> Idle(So.Puts(two, vs, v), v, 0, Gr.U(p)):
  match h:
    case Tuple{Tuple{+a1, Tuple{+a3, Tuple{+a4, +a5}}}, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, +b5}}}}}:
      (Inl{a}, (Inr{a1}, (Inl{a2}, (Inr{a3}, (Inr{a4}, (Inr{a5}, (Inr{b1}, (Inr{b2}, (Inr{b3}, (Inr{b4}, (Inr{b5}, Unit{})))))))))))

def at(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v), +p: Nat, +hp: Gc.Le(p, Ko.Size(two)), +nl: {R.Is.loose(So.Lk(two), p) == False{} : Bool}) -> Q.Same.at(So.Out(two, vs, v), v, p):
  kept(So.Puts(two, vs, v), v, 0, Gr.U(p), So.there(two, vs, v, s), idle(two, vs, v, p, (%Gr.nat(So.Lk(two), 103n) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; away(U32.is_eq(Gr.U(Nat.add(So.Lk(two), 103n)), Gr.U(p)), two, p, So.fits(two, v, s), hp, nl, {==})), (%Gr.nat(So.Lk(two), 22n) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; spec(U32.is_eq(Gr.U(Nat.add(So.Lk(two), 22n)), Gr.U(p)), two, p, So.fits(two, v, s), hp, nl, {==})), h))

def word(z: Bool, +two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v), +p: Nat, +hp: Gc.Le(p, Ko.Size(two)), +e: {R.Is.loose(So.Lk(two), p) == z : Bool}) -> R.One.sim(So.Lk(two), v, So.Out(two, vs, v), p):
  match z:
    case True{}:
      Inl{e}
    case False{}:
      Inr{at(two, vs, v, s, h, p, hp, e)}

def words(n: Nat, +two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v), +hn: Gc.Le(n, Ko.Size(two))) -> R.Words(n, So.Lk(two), v, So.Out(two, vs, v)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +hp = {K.le.trans(p, 1n+p, Ko.Size(two), K.le.succ(p, p, K.le.refl(p)), hn) : Gc.Le(p, Ko.Size(two))}
      (word(R.Is.loose(So.Lk(two), p), two, vs, v, s, h, p, hp, {==}), words(p, two, vs, v, s, h, hp))

def shared(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Nx.Sees(two, v, u)) -> Sc.Shared.same(u, v):
  match h:
    case Tuple{Tuple{a, Tuple{b, c}}, _}:
      (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), a), (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), b), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), c)))

# LEMMA
def sim(+two: Nat, +vs: So.Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Stands(two, vs, v)) -> R.Sim(two, v, So.Out(two, vs, v)):
  (words(Ko.Size(two), two, vs, v, s, h, K.le.refl(Ko.Size(two))), shared(two, v, So.Out(two, vs, v), Ns.sees(two, vs, v, s)))
