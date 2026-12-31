# A lane says of its own work that it has a result, or never will have one
# =========================================================================
#
# The proof of Say of ./lanes_jumps.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T

def Note.at(+id: Nat, +b: U32) -> U32:
  U32.add(Ls.At(id), U32.add(2, J.Other(b)))

# where the next dispatch finds the word again, in bytes
def Back(+id: Nat, +b: U32) -> U32:
  U32.add(S.Bytes(id), U32.shln(U32.add(2, b), 2n))

def One(+id: Nat, +b: U32, +x: U32) -> St.Stores():
  [St.Store{1, Note.at(id, b), x}]

def Two(+r: U32, +id: Nat, +b: U32, +x: U32) -> St.Stores():
  Con{St.Store{0, U32.add(r, G.At.echo()), Back(id, b)}, One(id, b, x)}

def Three(+r: U32, +id: Nat, +b: U32, +x: U32) -> St.Stores():
  Con{St.Store{0, U32.add(r, U32.inc(G.At.echo())), x}, Two(r, id, b, x)}

def All(+r: U32, +id: Nat, +b: U32, +x: U32) -> St.Stores():
  Con{St.Store{0, U32.add(r, 17), 0}, Three(r, id, b, x)}

def Reads(+vs: List<&2, U32>, +r: U32, +b: U32) -> Data:
  K.P2(S.Vars.has(vs, G.Rel(), r), S.Vars.has(vs, G.Bank(), b))

# a place of the slice
def spot(+vs: List<&2, U32>, +u: Mm.Buffers, +r: U32, +b: U32, +i: U32, k: Reads(vs, r, b)) -> R.Is(Ma.Add(G.V(G.Rel()), G.K(i)), vs, u, U32.add(r, i)):
  (h, _) = k
  R.bin(Sh.Bin.add{}, G.V(G.Rel()), G.K(i), vs, u, r, i, U32.add(r, i), h, {==}, {==})

# the record of the own work
def own(+cs: St.Stores(), +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: U32, +id: Nat, k: Reads(vs, r, b), t: St.There(cs, v), h: {St.Get(cs, v, 0, U32.add(r, G.At.own())) == Some{S.Bytes(id)} : Maybe<&2, U32>}) -> R.Is(G.M(G.K(G.At.own())), vs, St.After(cs, v), S.Bytes(id)):
  R.at(0, Ma.Add(G.V(G.Rel()), G.K(G.At.own())), vs, St.After(cs, v), U32.add(r, G.At.own()), S.Bytes(id), spot(vs, St.After(cs, v), r, b, G.At.own(), k),
    Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, U32.add(r, G.At.own())), St.Get(cs, v, 0, U32.add(r, G.At.own())), Some{S.Bytes(id)}, St.get(cs, v, 0, U32.add(r, G.At.own()), t), h))

def Rest3() -> Sh.Code:
  G.Hold(G.K(17), G.K(0), Ma.End())

def Rest2(+x: U32) -> Sh.Code:
  G.Hold(G.K(U32.add(G.At.echo(), 1)), G.K(x), Rest3())

def Rest1(+x: U32) -> Sh.Code:
  G.Hold(G.K(G.At.echo()), Ma.Add(G.M(G.K(G.At.own())), Ma.Shl(Ma.Add(G.K(2), G.V(G.Bank())), 2)), Rest2(x))

def later(+vs: List<&2, U32>, +u: Mm.Buffers, +r: U32, +b: U32, k: Reads(vs, r, b)) -> R.Is(Ma.Add(G.K(2), G.Later()), vs, u, U32.add(2, J.Other(b))):
  (_, h) = k
  R.bin(Sh.Bin.add{}, G.K(2), G.Later(), vs, u, 2, J.Other(b), U32.add(2, J.Other(b)), {==}, R.bin(Sh.Bin.xor{}, G.V(G.Bank()), G.K(1), vs, u, b, 1, J.Other(b), h, {==}, {==}), {==})

def again(+vs: List<&2, U32>, +u: Mm.Buffers, +r: U32, +b: U32, k: Reads(vs, r, b)) -> R.Is(Ma.Shl(Ma.Add(G.K(2), G.V(G.Bank())), 2), vs, u, U32.shln(U32.add(2, b), 2n)):
  (_, h) = k
  R.bin(Sh.Bin.shl{}, Ma.Add(G.K(2), G.V(G.Bank())), G.K(2), vs, u, U32.add(2, b), 2, U32.shln(U32.add(2, b), 2n), R.bin(Sh.Bin.add{}, G.K(2), G.V(G.Bank()), vs, u, 2, b, U32.add(2, b), {==}, h, {==}), {==}, T.shl(U32.add(2, b)))

def run(+vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +id: Nat, +b: U32, +x: U32, +k: Reads(vs, r, b), +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, +ho: {Me.Read(v, 0, U32.add(r, G.At.own())) == Some{S.Bytes(id)} : Maybe<&2, U32>},
  +i1: W.In(v, 1, Note.at(id, b)), +i2: W.In(v, 0, U32.add(r, G.At.echo())), +i3: W.In(v, 0, U32.add(r, U32.inc(G.At.echo()))), +i4: W.In(v, 0, U32.add(r, 17))) -> J.Runs(G.Say(Ma.K(x), Ma.End()), vs, v, vs, St.After(All(r, id, b, x), v)):
  +t1 = {(i1, Unit{}) : St.There(One(id, b, x), v)}
  +t2 = {(i2, t1) : St.There(Two(r, id, b, x), v)}
  +t3 = {(i3, t2) : St.There(Three(r, id, b, x), v)}
  +e = {Some{Me.St{vs, St.After(All(r, id, b, x), v)}} : Maybe<&2, Me.St>}
  T.put(1, Ma.Add(Ma.Shr(G.M(G.K(G.At.own())), 2), Ma.Add(G.K(2), G.Later())), G.K(x), Rest1(x), vs, Nil{}, v, Note.at(id, b), x, e, Unit{},
    R.bin(Sh.Bin.add{}, Ma.Shr(G.M(G.K(G.At.own())), 2), Ma.Add(G.K(2), G.Later()), vs, v, Ls.At(id), U32.add(2, J.Other(b)), Note.at(id, b),
      R.bin(Sh.Bin.shr{}, G.M(G.K(G.At.own())), G.K(2), vs, v, S.Bytes(id), 2, Ls.At(id), own(Nil{}, vs, v, r, b, id, k, Unit{}, ho), {==}, T.place(id, f)), later(vs, v, r, b, k), {==}), {==}, i1,
  T.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.echo())), Ma.Add(G.M(G.K(G.At.own())), Ma.Shl(Ma.Add(G.K(2), G.V(G.Bank())), 2)), Rest2(x), vs, One(id, b, x), v, U32.add(r, G.At.echo()), Back(id, b), e, t1, spot(vs, St.After(One(id, b, x), v), r, b, G.At.echo(), k),
    R.bin(Sh.Bin.add{}, G.M(G.K(G.At.own())), Ma.Shl(Ma.Add(G.K(2), G.V(G.Bank())), 2), vs, St.After(One(id, b, x), v), S.Bytes(id), U32.shln(U32.add(2, b), 2n), Back(id, b), own(One(id, b, x), vs, v, r, b, id, k, t1, ho), again(vs, St.After(One(id, b, x), v), r, b, k), {==}), i2,
  T.put(0, Ma.Add(G.V(G.Rel()), G.K(U32.add(G.At.echo(), 1))), G.K(x), Rest3(), vs, Two(r, id, b, x), v, U32.add(r, U32.inc(G.At.echo())), x, e, t2, spot(vs, St.After(Two(r, id, b, x), v), r, b, U32.inc(G.At.echo()), k), {==}, i3,
  T.put(0, Ma.Add(G.V(G.Rel()), G.K(17)), G.K(0), Ma.End(), vs, Three(r, id, b, x), v, U32.add(r, 17), 0, e, t3, spot(vs, St.After(Three(r, id, b, x), v), r, b, 17, k), {==}, i4, {==}))))

# What it wrote
# -------------

def got(+cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, +x: U32, t: St.There(cs, v), h: {St.Get(cs, v, b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(cs, v), b, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), b, i), St.Get(cs, v, b, i), Some{x}, St.get(cs, v, b, i, t), h)

# the last write is what is read
def top(+b: U32, +i: U32, +x: U32, +cs: St.Stores(), +v: Mm.Buffers, e: {U32.is_eq(b, b) == True{} : Bool}) -> {St.Get(Con{St.Store{b, i, x}, cs}, v, b, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(b, b), True{}, e) : {Bool.pick(Maybe<&2, U32>, Bool.and(_, U32.is_eq(i, i)), Some{x}, St.Get(cs, v, b, i)) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, St.Get(cs, v, b, i)) == Some{x} : Maybe<&2, U32>}
  {==}

# a write to another place of control
def under(+j: U32, +y: U32, +i: U32, +x: U32, +cs: St.Stores(), +v: Mm.Buffers, e: {U32.is_eq(j, i) == False{} : Bool}, h: {St.Get(cs, v, 0, i) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Con{St.Store{0, j, y}, cs}, v, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, St.Get(cs, v, 0, i)) == Some{x} : Maybe<&2, U32>}
  h

def said(+vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +id: Nat, +b: U32, +x: U32, +t: St.There(All(r, id, b, x), v), run: J.Runs(G.Say(Ma.K(x), Ma.End()), vs, v, vs, St.After(All(r, id, b, x), v))) ->
  Sigma<Mm.Buffers, u => J.Runs(G.Say(Ma.K(x), Ma.End()), vs, v, vs, u) & S.Note.is(u, id, U32.add(2, J.Other(b)), x) & {Me.Read(u, 0, U32.add(r, G.At.echo())) == Some{Back(id, b)} : Maybe<&2, U32>} &
    {Me.Read(u, 0, U32.add(r, U32.inc(G.At.echo()))) == Some{x} : Maybe<&2, U32>} & {Me.Read(u, 0, U32.add(r, 17)) == Some{0} : Maybe<&2, U32>} & J.Only(v, u, 1, [Note.at(id, b)]) &
      J.Only(v, u, 0, [U32.add(r, G.At.echo()), U32.add(r, U32.inc(G.At.echo())), U32.add(r, 17)]) & J.Only(v, u, 2, Nil{}) & J.Only(v, u, 3, Nil{})>:
  +cs = {All(r, id, b, x) : St.Stores()}
  +e = U32.add(r, G.At.echo())
  +f = U32.add(r, U32.inc(G.At.echo()))
  +g = U32.add(r, 17)
  (St.After(cs, v), (run, (got(cs, v, 1, Note.at(id, b), x, t, top(1, Note.at(id, b), x, Nil{}, v, {==})),
    (got(cs, v, 0, e, Back(id, b), t, under(g, 0, e, Back(id, b), Three(r, id, b, x), v, T.far(r, 17, G.At.echo(), {==}), under(f, x, e, Back(id, b), Two(r, id, b, x), v, T.far(r, U32.inc(G.At.echo()), G.At.echo(), {==}), top(0, e, Back(id, b), One(id, b, x), v, {==})))),
    (got(cs, v, 0, f, x, t, under(g, 0, f, x, Three(r, id, b, x), v, T.far(r, 17, U32.inc(G.At.echo()), {==}), top(0, f, x, Two(r, id, b, x), v, {==}))),
    (got(cs, v, 0, g, 0, t, top(0, g, 0, Three(r, id, b, x), v, {==})),
    (T.only(cs, v, 1, t), (+i => h => T.only(cs, v, 0, t)(i)(T.turn(U32.is_eq(e, i), U32.is_eq(f, i), U32.is_eq(g, i), h)), (T.only(cs, v, 2, t), T.only(cs, v, 3, t))))))))))

# LEMMA
def say.law() -> J.Say.law():
  +vs => +v => +two => +id => +b => +x => +hr => +hb => _ => +ho => +f => +w1 => +w2 => +w3 => +w4 =>
    +r = Gr.U(Sl.Slice.links(two))
    +i1 = T.in.some(v, 1, Note.at(id, b), w1)
    +i2 = T.in.some(v, 0, U32.add(r, G.At.echo()), w2)
    +i3 = T.in.some(v, 0, U32.add(r, U32.inc(G.At.echo())), w3)
    +i4 = T.in.some(v, 0, U32.add(r, 17), w4)
    said(vs, v, r, id, b, x, (i4, (i3, (i2, (i1, Unit{})))), run(vs, v, r, id, b, x, (hr, hb), f, ho, i1, i2, i3, i4))
