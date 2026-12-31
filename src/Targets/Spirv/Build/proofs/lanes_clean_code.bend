# lanes: what the code of Clean does
# ==================================
#
# Clean of ../../Machine/group.bend on a slice: from any hp, lim, from, to, top and full it comes to the registers of lanes_show.bend, Space.empty. rel: where the words
# behind the machine start in the slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro

def Read(+bs: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}

# Far places
# ----------

def far.if(b: Bool, +x: U32, +i: U32, h: {U32.is_le(64, x) == True{} : Bool}, low: {U32.is_le(64, i) == False{} : Bool}, e: {U32.is_eq(x, i) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, U32.is_le(64, i), False{}, Equal.sym(Bool, U32.is_le(64, i), True{}, (%No.eq.of(x, i, e) : {U32.is_le(64, _) == True{} : Bool}; h)), low)
    case False{}:
      {==}

# a word from 64 on is none of those before
def far(+x: U32, +i: U32, h: {U32.is_le(64, x) == True{} : Bool}, low: {U32.is_le(64, i) == False{} : Bool}) -> {U32.is_eq(x, i) == False{} : Bool}:
  far.if(U32.is_eq(x, i), x, i, h, low, {==})

# Freeze
# ------

def Slack8() -> U32:
  U32.shln(G.Slack(), 3n)

# what is written, with the old space at o
def Frozen(+o: U32, cs: St.Stores()) -> St.Stores():
  Con{St.Store{0, 26, U32.add(o, Slack8())}, Con{St.Store{0, 22, U32.add(o, Slack8())}, Con{St.Store{0, 24, o}, Con{St.Store{0, 20, o}, Con{St.Store{0, 42, o}, cs}}}}}

def Frozen.vars(+o: U32, us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.T(), U32.add(o, Slack8())}, Con{Le.Known{G.T(), o}, us}}

def Freeze.rest() -> Sh.Code:
  Ma.Put(0, Ma.K(G.Reg.old()), Ma.V(G.T()), Ma.Put(0, Ma.K(20), Ma.V(G.T()), Ma.Put(0, Ma.K(24), Ma.V(G.T()), Ma.Let(G.T(), Ma.Add(Ma.V(G.T()), Ma.K(Slack8())), Ma.Put(0, Ma.K(22), Ma.V(G.T()), Ma.Put(0, Ma.K(26), Ma.V(G.T()), Ma.End()))))))

# LAW: the old space starts and ends at o, where the word e says
def freeze(+e: Sh.Exp, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +o: U32, +r: Le.Room(vs), +g: Le.Yes(Le.Sets.ok(us)), +t: St.There(Frozen(o, cs), bs), h: {Ro.Ev(e, n, us, vs, cs, bs) == Some{o} : Maybe<&2, U32>}) ->
  {Me.Code.run(G.Freeze(e), n, 0, 0, Le.Puts(us, vs), St.After(cs, bs)) == Some{Me.St{Le.Puts(Frozen.vars(o, us), vs), St.After(Frozen(o, cs), bs)}} : Maybe<&2, Me.St>}:
  (_, (_, (_, (_, (_, +t0))))) = t
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Freeze(e), n, 0, 0, Le.Puts(us, vs), St.After(cs, bs)), Me.Code.run(Freeze.rest(), n, 0, 0, Le.Puts(Con{Le.Known{G.T(), o}, us}, vs), St.After(cs, bs)),
    Some{Me.St{Le.Puts(Frozen.vars(o, us), vs), St.After(Frozen(o, cs), bs)}},
    Ro.set(G.T(), e, Freeze.rest(), n, us, vs, cs, bs, o, r, g, t0, h),
    Ro.row(Freeze.rest(), n, Con{Le.Known{G.T(), o}, us}, vs, cs, bs, Ro.Env{Frozen.vars(o, us), Frozen(o, cs)}, r, g, {==}, t, {==}))

# Clean
# -----

def Begun(+p: U32, +l: U32, +rel: U32) -> St.Stores():
  [St.Store{0, U32.add(rel, G.At.copy()), 0}, St.Store{0, U32.add(rel, G.At.follow()), 0}, St.Store{0, 18, l}, St.Store{0, 16, p}]

def Cleaned(+p: U32, +l: U32, +o: U32, +rel: U32) -> St.Stores():
  Frozen(o, Begun(p, l, rel))

def begun.not(+p: U32, +l: U32, +rel: U32, +i: U32, a: {U32.is_eq(U32.add(rel, G.At.copy()), i) == False{} : Bool}, b: {U32.is_eq(U32.add(rel, G.At.follow()), i) == False{} : Bool}, c: {St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i) == True{} : Bool}) ->
  {St.Not(Begun(p, l, rel), 0, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.copy()), i), False{}, a) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(U32.add(rel, G.At.follow()), i)), St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.follow()), i), False{}, b) : {Bool.and(Bool.not(_), St.Not([St.Store{0, 18, l}, St.Store{0, 16, p}], 0, i)) == True{} : Bool}
  c

def Known(+rel: U32) -> Le.Sets():
  [Le.Known{G.Rel(), rel}]

# LAW: the nursery starts at p and ends at l, the old space starts at o, and nothing of a cell is still to copy
def clean(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +rel: U32, +p: U32, +l: U32, +o: U32, +r: Le.Room(vs), +t: St.There(Cleaned(p, l, o, rel), bs),
  hp: Read(bs, G.Reg.start(), p), hl: Read(bs, G.Reg.lim(), l), ho: Read(bs, G.Reg.old(), o), +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}) ->
  {Me.Code.run(G.Clean(), n, 0, 0, Le.Puts(Known(rel), vs), bs) == Some{Me.St{Le.Puts(Frozen.vars(o, Known(rel)), vs), St.After(Cleaned(p, l, o, rel), bs)}} : Maybe<&2, Me.St>}:
  (_, (_, (_, (_, (_, (+i4, (+i3, (+i2, (+i1, _))))))))) = t
  +us = Known(rel)
  +vz = Le.Puts(us, vs)
  +e = G.Reg(G.Reg.old())
  +d4 = G.Freeze(e)
  +d3 = G.Hold(G.K(G.At.copy()), G.K(0), d4)
  +d2 = G.Hold(G.K(G.At.follow()), G.K(0), d3)
  +d1 = Ma.Put(0, G.K(18), G.Reg(G.Reg.lim()), d2)
  +c1 = {[St.Store{0, 16, p}] : St.Stores()}
  +c2 = {[St.Store{0, 18, l}, St.Store{0, 16, p}] : St.Stores()}
  +c3 = {[St.Store{0, U32.add(rel, G.At.follow()), 0}, St.Store{0, 18, l}, St.Store{0, 16, p}] : St.Stores()}
  +c4 = Begun(p, l, rel)
  +end = {Some{Me.St{Le.Puts(Frozen.vars(o, us), vs), St.After(Cleaned(p, l, o, rel), bs)}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Clean(), n, 0, 0, vz, bs), Me.Code.run(d1, n, 0, 0, vz, St.After(c1, bs)), end,
    Ro.put(0, G.K(16), G.Reg(G.Reg.start()), d1, n, us, vs, Nil{}, bs, 16, p, r, {==}, Unit{}, {==}, hp, i1),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d1, n, 0, 0, vz, St.After(c1, bs)), Me.Code.run(d2, n, 0, 0, vz, St.After(c2, bs)), end,
      Ro.put(0, G.K(18), G.Reg(G.Reg.lim()), d2, n, us, vs, c1, bs, 18, l, r, {==}, (i1, Unit{}), {==}, hl, i2),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d2, n, 0, 0, vz, St.After(c2, bs)), Me.Code.run(d3, n, 0, 0, vz, St.After(c3, bs)), end,
        Ro.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.follow())), G.K(0), d3, n, us, vs, c2, bs, U32.add(rel, G.At.follow()), 0, r, {==}, (i2, (i1, Unit{})), {==}, {==}, i3),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d3, n, 0, 0, vz, St.After(c3, bs)), Me.Code.run(d4, n, 0, 0, vz, St.After(c4, bs)), end,
          Ro.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.copy())), G.K(0), d4, n, us, vs, c3, bs, U32.add(rel, G.At.copy()), 0, r, {==}, (i3, (i2, (i1, Unit{}))), {==}, {==}, i4),
          freeze(e, n, us, vs, c4, bs, o, r, {==}, t,
            Equal.trans(Maybe<&2, U32>, St.Get(c4, bs, 0, G.Reg.old()), Me.Read(bs, 0, G.Reg.old()), Some{o},
              St.get.not(c4, bs, 0, G.Reg.old(), begun.not(p, l, rel, G.Reg.old(), far(U32.add(rel, G.At.copy()), G.Reg.old(), c, {==}), far(U32.add(rel, G.At.follow()), G.Reg.old(), f, {==}), {==})), ho))))))
