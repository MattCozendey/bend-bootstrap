# lanes: what the code of Record does
# ===================================
#
# Record of ../../Machine/group.bend for one entry, and for all of them. An entry gets a record when it was not offered yet and its frame waits: six words of the memory from the start of the free nursery on,
# which begin with the pointer to the frame, and all flags are 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Sc

# The words of a record
# ---------------------

# the two links of the entry i: its record, and its phase
def Rec.at(+rel: U32, +i: U32) -> U32:
  U32.add(rel, U32.add(64, U32.shln(i, 1n)))

def Phase.at(+rel: U32, +i: U32) -> U32:
  U32.add(rel, U32.add(65, U32.shln(i, 1n)))

# the word k of the record at the address hp
def Spot(+hp: U32, +k: U32) -> U32:
  U32.add(O.Right(hp, 2n), k)

def Links0(+rel: U32, +i: U32) -> St.Stores():
  [St.Store{0, Phase.at(rel, i), 4}, St.Store{0, Rec.at(rel, i), 0}]

def Links1(+rel: U32, +i: U32, +hp: U32) -> St.Stores():
  Con{St.Store{0, Phase.at(rel, i), 0}, Con{St.Store{0, Rec.at(rel, i), hp}, Links0(rel, i)}}

def Flags0(+hp: U32) -> St.Stores():
  [St.Store{1, Spot(hp, 10), 0}, St.Store{1, Spot(hp, 9), 0}, St.Store{1, Spot(hp, 7), 0}, St.Store{1, Spot(hp, 6), 0}, St.Store{1, Spot(hp, 3), 0}, St.Store{1, Spot(hp, 2), 0}]

# the words of the memory. fl, fh: the pointer to the frame
def Written(+hp: U32, +fl: U32, +fh: U32) -> St.Stores():
  Con{St.Store{1, Spot(hp, 1), fh}, Con{St.Store{1, Spot(hp, 0), fl}, Flags0(hp)}}

# r: whether the entry was not offered yet; k: whether its frame waits
def Recs(r: Bool, k: Bool, +rel: U32, +i: U32, +hp: U32, +fl: U32, +fh: U32) -> St.Stores():
  match r k:
    case False{} _:
      Nil{}
    case True{} False{}:
      Links0(rel, i)
    case True{} True{}:
      Con{St.Store{0, 16, U32.add(hp, 48)}, Kn.Over(Written(hp, fl, fh), Links1(rel, i, hp))}

def Recs.vars(r: Bool, +u: U32, us: Le.Sets()) -> Le.Sets():
  match r:
    case True{}:
      Con{Le.Known{G.U0(), u}, us}
    case False{}:
      us

# where the frame of the entry i is, when the watched frames end at ba
def Root(+ba: U32, +i: U32) -> U32:
  U32.sub(U32.add(O.Right(ba, 2n), O.Left(i, 1n)), 1918)

def Range(+i: U32, +ri: U32, +en: U32) -> Bool:
  Bool.and(U32.is_ge(i, ri), U32.is_lt(i, en))

def Waits(+fw: U32) -> Bool:
  U32.is_ne(U32.and(fw, 1), 0)

# What is there
# -------------

def Rooms(+bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32) -> Data:
  K.P2(K.P2(W.In(bs, 0, 16), K.P2(W.In(bs, 0, Rec.at(rel, i)), W.In(bs, 0, Phase.at(rel, i)))), K.P2(K.P2(W.In(bs, 1, Spot(hp, 0)), K.P2(W.In(bs, 1, Spot(hp, 1)), K.P2(W.In(bs, 1, Spot(hp, 2)), W.In(bs, 1, Spot(hp, 3))))),
    K.P2(K.P2(W.In(bs, 1, Spot(hp, 6)), W.In(bs, 1, Spot(hp, 7))), K.P2(W.In(bs, 1, Spot(hp, 9)), W.In(bs, 1, Spot(hp, 10))))))

def Off(+rel: U32, +i: U32) -> Data:
  K.P2({U32.is_le(64, Rec.at(rel, i)) == True{} : Bool}, {U32.is_le(64, Phase.at(rel, i)) == True{} : Bool})

# a register under one write to a link
def past(+a: U32, +i: U32, +y: U32, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, h: {U32.is_le(64, a) == True{} : Bool}, l: {U32.is_le(64, i) == False{} : Bool}, r: {St.Get(cs, bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Con{St.Store{0, a, y}, cs}, bs, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(a, i), False{}, Cc.far(a, i, h, l)) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, St.Get(cs, bs, 0, i)) == Some{x} : Maybe<&2, U32>}
  r

def past.links0(+rel: U32, +i: U32, +j: U32, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, o: Off(rel, i), +l: {U32.is_le(64, j) == False{} : Bool}, r: {St.Get(cs, bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Kn.Over(Links0(rel, i), cs), bs, 0, j) == Some{x} : Maybe<&2, U32>}:
  (a, b) = o
  past(Phase.at(rel, i), j, 4, Con{St.Store{0, Rec.at(rel, i), 0}, cs}, bs, x, b, l, past(Rec.at(rel, i), j, 0, cs, bs, x, a, l, r))

def past.links1(+rel: U32, +i: U32, +hp: U32, +j: U32, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +o: Off(rel, i), +l: {U32.is_le(64, j) == False{} : Bool}, r: {St.Get(cs, bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Kn.Over(Links1(rel, i, hp), cs), bs, 0, j) == Some{x} : Maybe<&2, U32>}:
  (+a, +b) = o
  past(Phase.at(rel, i), j, 0, Con{St.Store{0, Rec.at(rel, i), hp}, Kn.Over(Links0(rel, i), cs)}, bs, x, b, l, past(Rec.at(rel, i), j, hp, Kn.Over(Links0(rel, i), cs), bs, x, a, l, past.links0(rel, i, j, cs, bs, x, o, l, r)))

# Steps
# -----

# a write to the word k of the record at hp
def rec(+c: Kn.At, +k: U32, +e: Sh.Exp, +d: Sh.Code, +hp: U32, +x: U32, +z: Kn.At, +f: Kn.Fine(c), h: Kn.Reads(c, 0, 16, hp), he: Kn.Ev(c, e, x), i: Kn.In(c, 1, Spot(hp, k)), next: Kn.Does(d, Kn.Written(c, 1, Spot(hp, k), x), z)) -> Kn.Does(G.Rec.put(G.Reg(16), G.K(k), e, d), c, z):
  Kn.put(c, 1, Ma.Add(Ma.Shr(G.Reg(16), 2), G.K(k)), e, d, Spot(hp, k), x, z, f,
    Kn.op(c, Sh.Bin.add{}, Ma.Shr(G.Reg(16), 2), G.K(k), O.Right(hp, 2n), k, Spot(hp, k), Kn.op(c, Sh.Bin.shr{}, G.Reg(16), G.K(2), hp, 2, O.Right(hp, 2n), Sc.reg(c, 16, hp, h), Sc.const(c, 2), {==}), Sc.const(c, k), {==}), he, i, next)

# a write to a link
def hold(+c: Kn.At, +rel: U32, +i: U32, +e: Sh.Exp, +d: Sh.Code, +x: U32, +z: Kn.At, +f: Kn.Fine(c), er: Kn.Ev(c, G.V(G.Rel()), rel), he: Kn.Ev(c, e, x), hi: Kn.In(c, 0, U32.add(rel, i)), next: Kn.Does(d, Kn.Written(c, 0, U32.add(rel, i), x), z)) -> Kn.Does(G.Hold(G.K(i), e, d), c, z):
  Kn.put(c, 0, Ma.Add(G.V(G.Rel()), G.K(i)), e, d, U32.add(rel, i), x, z, f, Kn.op(c, Sh.Bin.add{}, G.V(G.Rel()), G.K(i), rel, i, U32.add(rel, i), er, Sc.const(c, i), {==}), he, hi, next)

def flags(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +h: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, hp), +i2: W.In(bs, 1, Spot(hp, 2)), +i3: W.In(bs, 1, Spot(hp, 3)), +i6: W.In(bs, 1, Spot(hp, 6)), +i7: W.In(bs, 1, Spot(hp, 7)),
  +i9: W.In(bs, 1, Spot(hp, 9)), +i10: W.In(bs, 1, Spot(hp, 10))) -> Kn.Does(G.Record.flags(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Flags0(hp), cs), bs}):
  +c0 = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +c1 = Kn.Written(c0, 1, Spot(hp, 2), 0)
  +c2 = Kn.Written(c1, 1, Spot(hp, 3), 0)
  +c3 = Kn.Written(c2, 1, Spot(hp, 6), 0)
  +c4 = Kn.Written(c3, 1, Spot(hp, 7), 0)
  +c5 = Kn.Written(c4, 1, Spot(hp, 9), 0)
  +z = Kn.Written(c5, 1, Spot(hp, 10), 0)
  +f1 = Kn.fine.put(c0, 1, Spot(hp, 2), 0, f, i2)
  +f2 = Kn.fine.put(c1, 1, Spot(hp, 3), 0, f1, i3)
  +f3 = Kn.fine.put(c2, 1, Spot(hp, 6), 0, f2, i6)
  +f4 = Kn.fine.put(c3, 1, Spot(hp, 7), 0, f3, i7)
  +f5 = Kn.fine.put(c4, 1, Spot(hp, 9), 0, f4, i9)
  +d5 = G.Rec.put(G.Reg(16), G.K(10), G.K(0), Ma.End())
  +d4 = G.Rec.put(G.Reg(16), G.K(9), G.K(0), d5)
  +d3 = G.Rec.put(G.Reg(16), G.K(7), G.K(0), d4)
  +d2 = G.Rec.put(G.Reg(16), G.K(6), G.K(0), d3)
  +d1 = G.Rec.put(G.Reg(16), G.K(3), G.K(0), d2)
  rec(c0, 2, G.K(0), d1, hp, 0, z, f, h, {==}, i2, rec(c1, 3, G.K(0), d2, hp, 0, z, f1, h, {==}, i3, rec(c2, 6, G.K(0), d3, hp, 0, z, f2, h, {==}, i6, rec(c3, 7, G.K(0), d4, hp, 0, z, f3, h, {==}, i7, rec(c4, 9, G.K(0), d5, hp, 0, z, f4, h, {==}, i9, rec(c5, 10, G.K(0), Ma.End(), hp, 0, z, f5, h, {==}, i10, Kn.end(z)))))))

def Name.code() -> Sh.Code:
  G.Rec.put(G.Reg(16), G.K(0), Sh.Exp.at{1, G.V(G.U0())}, G.Rec.put(G.Reg(16), G.K(1), Sh.Exp.at{1, Ma.Add(G.V(G.U0()), G.K(1))}, Ma.Put(0, G.K(16), Ma.Add(G.Reg(16), G.K(48)), Ma.End())))

# the pointer to the frame, which is at the word u, goes to the record, and the nursery goes on behind it
def names(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +u: U32, +fl: U32, +fh: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +h: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, hp), +eu: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.U0()), u),
  +hl: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 1, u, fl), +hh: Kn.Reads(Kn.At{n, us, vs, Con{St.Store{1, Spot(hp, 0), fl}, cs}, bs}, 1, U32.add(u, 1), fh), +i16: W.In(bs, 0, 16), +i0: W.In(bs, 1, Spot(hp, 0)), +i1: W.In(bs, 1, Spot(hp, 1))) ->
  Kn.Does(Name.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Con{St.Store{0, 16, U32.add(hp, 48)}, Con{St.Store{1, Spot(hp, 1), fh}, Con{St.Store{1, Spot(hp, 0), fl}, cs}}}, bs}):
  +c0 = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +c1 = Kn.Written(c0, 1, Spot(hp, 0), fl)
  +c2 = Kn.Written(c1, 1, Spot(hp, 1), fh)
  +z = Kn.Written(c2, 0, 16, U32.add(hp, 48))
  +f1 = Kn.fine.put(c0, 1, Spot(hp, 0), fl, f, i0)
  +f2 = Kn.fine.put(c1, 1, Spot(hp, 1), fh, f1, i1)
  +d2 = Ma.Put(0, G.K(16), Ma.Add(G.Reg(16), G.K(48)), Ma.End())
  +d1 = G.Rec.put(G.Reg(16), G.K(1), Sh.Exp.at{1, Ma.Add(G.V(G.U0()), G.K(1))}, d2)
  rec(c0, 0, Sh.Exp.at{1, G.V(G.U0())}, d1, hp, fl, z, f, h, Kn.at(c0, 1, G.V(G.U0()), u, fl, eu, hl), i0,
    rec(c1, 1, Sh.Exp.at{1, Ma.Add(G.V(G.U0()), G.K(1))}, d2, hp, fh, z, f1, h, Kn.at(c1, 1, Ma.Add(G.V(G.U0()), G.K(1)), U32.add(u, 1), fh, Kn.op(c1, Sh.Bin.add{}, G.V(G.U0()), G.K(1), u, 1, U32.add(u, 1), eu, {==}, {==}), hh), i1,
      Kn.put(c2, 0, G.K(16), Ma.Add(G.Reg(16), G.K(48)), Ma.End(), 16, U32.add(hp, 48), z, f2, {==}, Kn.op(c2, Sh.Bin.add{}, G.Reg(16), G.K(48), hp, 48, U32.add(hp, 48), Sc.reg(c2, 16, hp, h), {==}, {==}), i16, Kn.end(z))))

def Wait.code(+i: U32) -> Sh.Code:
  G.Hold(G.K(U32.add(64, U32.shln(i, 1n))), G.Reg(16), G.Hold(G.K(U32.add(65, U32.shln(i, 1n))), G.K(0), G.Seq(G.Record.flags(), Name.code())))

def Ask.code(+i: U32) -> Sh.Code:
  G.When(Ma.And(G.Flags(Sh.Exp.at{1, G.V(G.U0())}), G.K(1)), Wait.code(i))

# the record is made
def waits(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32, +u: U32, +fl: U32, +fh: U32, +f: Kn.Fine(Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs}), +ro: Rooms(bs, rel, i, hp), +o: Off(rel, i), +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel),
  +eu: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.U0()), u), +h16: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, hp), +hl: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 1, u, fl), +hh: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 1, U32.add(u, 1), fh),
  +nl: {St.Not(Flags0(hp), 1, u) == True{} : Bool}, +nh: {St.Not(Con{St.Store{1, Spot(hp, 0), fl}, Flags0(hp)}, 1, U32.add(u, 1)) == True{} : Bool}) ->
  Kn.Does(Wait.code(i), Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs}, Kn.At{n, us, vs, Kn.Over(Recs(True{}, True{}, rel, i, hp, fl, fh), cs), bs}):
  (+r, (+g, +t0)) = f
  ((+i16, (+ia, +ib)), ((+i0, (+i1, (+i2, +i3))), ((+i6, +i7), (+i9, +i10)))) = ro
  +cs0 = Kn.Over(Links0(rel, i), cs)
  +cs2 = Kn.Over(Links1(rel, i, hp), cs)
  +cs3 = Kn.Over(Flags0(hp), cs2)
  +c0 = {Kn.At{n, us, vs, cs0, bs} : Kn.At}
  +c1 = Kn.Written(c0, 0, Rec.at(rel, i), hp)
  +z = {Kn.At{n, us, vs, Kn.Over(Recs(True{}, True{}, rel, i, hp, fl, fh), cs), bs} : Kn.At}
  +f1 = Kn.fine.put(c0, 0, Rec.at(rel, i), hp, f, ia)
  +f2 = Kn.fine.put(c1, 0, Phase.at(rel, i), 0, f1, ib)
  +d2 = G.Seq(G.Record.flags(), Name.code())
  +h2 = past.links1(rel, i, hp, 16, cs, bs, hp, o, {==}, h16)
  hold(c0, rel, U32.add(64, U32.shln(i, 1n)), G.Reg(16), G.Hold(G.K(U32.add(65, U32.shln(i, 1n))), G.K(0), d2), hp, z, f, er, Sc.reg(c0, 16, hp, past.links0(rel, i, 16, cs, bs, hp, o, {==}, h16)), ia,
    hold(c1, rel, U32.add(65, U32.shln(i, 1n)), G.K(0), d2, 0, z, f1, er, {==}, ib,
      Kn.seq(G.Record.flags(), Name.code(), n, vs, bs, us, cs2, us, cs3, z, flags(n, us, vs, cs2, bs, hp, f2, h2, i2, i3, i6, i7, i9, i10),
        names(n, us, vs, cs3, bs, hp, u, fl, fh, (r, (g, (i10, (i9, (i7, (i6, (i3, (i2, (ib, (ia, t0)))))))))), h2, eu,
          Equal.trans(Maybe<&2, U32>, St.Get(cs3, bs, 1, u), St.Get(cs, bs, 1, u), Some{fl}, Kn.not.over(Flags0(hp), cs2, bs, 1, u, nl), hl),
          Equal.trans(Maybe<&2, U32>, St.Get(Con{St.Store{1, Spot(hp, 0), fl}, cs3}, bs, 1, U32.add(u, 1)), St.Get(cs, bs, 1, U32.add(u, 1)), Some{fh}, Kn.not.over(Con{St.Store{1, Spot(hp, 0), fl}, Flags0(hp)}, cs2, bs, 1, U32.add(u, 1), nh), hh), i16, i0, i1))))

def asks.pick(k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32, +fl: U32, +fh: U32, h: Kn.Does(Wait.code(i), Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs}, Kn.At{n, us, vs, Kn.Over(Recs(True{}, True{}, rel, i, hp, fl, fh), cs), bs})) ->
  Kn.Does(Bool.pick(Sh.Code, k, Wait.code(i), Ma.End()), Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs}, Kn.At{n, us, vs, Kn.Over(Recs(True{}, k, rel, i, hp, fl, fh), cs), bs}):
  match k:
    case True{}:
      h
    case False{}:
      Kn.end(Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs})

# the frame of the entry says whether it waits
def asks(+k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32, +u: U32, +fl: U32, +fh: U32, +fw: U32, +f: Kn.Fine(Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs}), +ro: Rooms(bs, rel, i, hp), +o: Off(rel, i), +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel),
  +eu: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.U0()), u), +h16: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, hp), +hl: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 1, u, fl), +hh: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 1, U32.add(u, 1), fh), +hw: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 1, U32.add(O.Right(fl, 2n), 1), fw),
  +nl: {St.Not(Flags0(hp), 1, u) == True{} : Bool}, +nh: {St.Not(Con{St.Store{1, Spot(hp, 0), fl}, Flags0(hp)}, 1, U32.add(u, 1)) == True{} : Bool}, +ek: {Waits(fw) == k : Bool}) ->
  Kn.Does(Ask.code(i), Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs}, Kn.At{n, us, vs, Kn.Over(Recs(True{}, k, rel, i, hp, fl, fh), cs), bs}):
  +c0 = {Kn.At{n, us, vs, Kn.Over(Links0(rel, i), cs), bs} : Kn.At}
  +w = {Sh.Exp.at{1, G.V(G.U0())} : Sh.Exp}
  Kn.ask(k, Ma.And(G.Flags(w), G.K(1)), Wait.code(i), Ma.End(), c0, U32.and(fw, 1), Kn.At{n, us, vs, Kn.Over(Recs(True{}, k, rel, i, hp, fl, fh), cs), bs}, f,
    Kn.op(c0, Sh.Bin.and{}, G.Flags(w), G.K(1), fw, 1, U32.and(fw, 1), Kn.at(c0, 1, Ma.Add(Ma.Shr(w, 2), G.K(1)), U32.add(O.Right(fl, 2n), 1), fw,
      Kn.op(c0, Sh.Bin.add{}, Ma.Shr(w, 2), G.K(1), O.Right(fl, 2n), 1, U32.add(O.Right(fl, 2n), 1), Kn.op(c0, Sh.Bin.shr{}, w, G.K(2), fl, 2, O.Right(fl, 2n), Kn.at(c0, 1, G.V(G.U0()), u, fl, eu, hl), {==}, {==}), {==}, {==}), hw), {==}, {==}), ek,
    asks.pick(k, n, us, vs, cs, bs, rel, i, hp, fl, fh, waits(n, us, vs, cs, bs, rel, i, hp, u, fl, fh, f, ro, o, er, eu, h16, hl, hh, nl, nh)))

def Link.code(+i: U32) -> Sh.Code:
  G.Hold(G.K(U32.add(64, U32.shln(i, 1n))), G.K(0), G.Hold(G.K(U32.add(65, U32.shln(i, 1n))), G.K(4), Ask.code(i)))

def Root.code(+i: U32) -> Sh.Code:
  Ma.Let(G.U0(), G.Root(G.K(i)), Link.code(i))

def range(+c: Kn.At, +i: U32, +ri: U32, +en: U32, h: Kn.Ev(c, G.V(G.Ripe()), ri), g: Kn.Ev(c, G.V(G.Ent()), en)) -> Kn.Ev(c, Ma.And(Ma.Ge(G.K(i), G.V(G.Ripe())), Ma.Lt(G.K(i), G.V(G.Ent()))), U32.and(Me.Bit(U32.is_ge(i, ri)), Me.Bit(U32.is_lt(i, en)))):
  Kn.op(c, Sh.Bin.and{}, Ma.Ge(G.K(i), G.V(G.Ripe())), Ma.Lt(G.K(i), G.V(G.Ent())), Me.Bit(U32.is_ge(i, ri)), Me.Bit(U32.is_lt(i, en)), U32.and(Me.Bit(U32.is_ge(i, ri)), Me.Bit(U32.is_lt(i, en))),
    Kn.op(c, Sh.Bin.ge{}, G.K(i), G.V(G.Ripe()), i, ri, Me.Bit(U32.is_ge(i, ri)), Sc.const(c, i), h, {==}), Kn.op(c, Sh.Bin.lt{}, G.K(i), G.V(G.Ent()), i, en, Me.Bit(U32.is_lt(i, en)), Sc.const(c, i), g, {==}), {==})

def root(+c: Kn.At, +i: U32, +ba: U32, h: Kn.Reads(c, 0, 54, ba)) -> Kn.Ev(c, G.Root(G.K(i)), Root(ba, i)):
  +a = O.Right(ba, 2n)
  +b = O.Left(i, 1n)
  Kn.op(c, Sh.Bin.sub{}, Ma.Add(Ma.Shr(G.Reg(54), 2), Ma.Shl(G.K(i), 1)), G.K(1918), U32.add(a, b), 1918, Root(ba, i),
    Kn.op(c, Sh.Bin.add{}, Ma.Shr(G.Reg(54), 2), Ma.Shl(G.K(i), 1), a, b, U32.add(a, b), Kn.op(c, Sh.Bin.shr{}, G.Reg(54), G.K(2), ba, 2, a, Sc.reg(c, 54, ba, h), Sc.const(c, 2), {==}), Kn.op(c, Sh.Bin.shl{}, G.K(i), G.K(1), i, 1, b, Sc.const(c, i), Sc.const(c, 1), {==}), {==}), Sc.const(c, 1918), {==})

# what the lane reads of the frame of an entry whose record it makes: the pointer at the word u, and the flags fw of the frame. These words are none of the record
def Named(r: Bool, +k: Bool, +cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +u: U32, +fl: U32, +fh: U32, +fw: U32) -> Data:
  match r:
    case False{}:
      Unit
    case True{}:
      K.P2(K.P2({St.Get(cs, bs, 1, u) == Some{fl} : Maybe<&2, U32>}, K.P2({St.Get(cs, bs, 1, U32.add(u, 1)) == Some{fh} : Maybe<&2, U32>}, {St.Get(cs, bs, 1, U32.add(O.Right(fl, 2n), 1)) == Some{fw} : Maybe<&2, U32>})),
        K.P2(K.P2({St.Not(Flags0(hp), 1, u) == True{} : Bool}, {St.Not(Con{St.Store{1, Spot(hp, 0), fl}, Flags0(hp)}, 1, U32.add(u, 1)) == True{} : Bool}), {Waits(fw) == k : Bool}))

def in.rec(+bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32, h: Rooms(bs, rel, i, hp)) -> W.In(bs, 0, Rec.at(rel, i)):
  ((_, (a, _)), _) = h
  a

def in.phase(+bs: Mm.Buffers, +rel: U32, +i: U32, +hp: U32, h: Rooms(bs, rel, i, hp)) -> W.In(bs, 0, Phase.at(rel, i)):
  ((_, (_, a)), _) = h
  a

# LAW: Record of the entry i
def record(r: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +i: U32, +ri: U32, +en: U32, +ba: U32, +hp: U32, +fl: U32, +fh: U32, +fw: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +ro: Rooms(bs, rel, i, hp), +o: Off(rel, i),
  +er: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel), +e1: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ripe()), ri), +e2: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), en), +h16: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 16, hp), +h54: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 54, ba), +e: {Range(i, ri, en) == r : Bool},
  +m: Named(r, k, cs, bs, hp, Root(ba, i), fl, fh, fw)) ->
  Kn.Does(G.Record(i), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Recs.vars(r, Root(ba, i), us), vs, Kn.Over(Recs(r, k, rel, i, hp, fl, fh), cs), bs}):
  match r m:
    case False{} _:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +a = U32.is_ge(i, ri)
      +b = U32.is_lt(i, en)
      Kn.ask(False{}, Ma.And(Ma.Ge(G.K(i), G.V(G.Ripe())), Ma.Lt(G.K(i), G.V(G.Ent()))), Root.code(i), Ma.End(), c, U32.and(Me.Bit(a), Me.Bit(b)), c, f, range(c, i, ri, en, e1, e2), Equal.trans(Bool, U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0), Bool.and(a, b), False{}, Kn.both(a, b), e), Kn.end(c))
    case True{} Tuple{Tuple{+hl, Tuple{+hh, +hw}}, Tuple{Tuple{+nl, +nh}, +ek}}:
      +ia = in.rec(bs, rel, i, hp, ro)
      +ib = in.phase(bs, rel, i, hp, ro)
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +u = Root(ba, i)
      +a = U32.is_ge(i, ri)
      +b = U32.is_lt(i, en)
      +us1 = {Con{Le.Known{G.U0(), u}, us} : Le.Sets()}
      +c1 = {Kn.At{n, us1, vs, cs, bs} : Kn.At}
      +c2 = Kn.Written(c1, 0, Rec.at(rel, i), 0)
      +f1 = Kn.fine.set(c, G.U0(), u, f, {==})
      +f2 = Kn.fine.put(c1, 0, Rec.at(rel, i), 0, f1, ia)
      +f3 = Kn.fine.put(c2, 0, Phase.at(rel, i), 4, f2, ib)
      +z = {Kn.At{n, us1, vs, Kn.Over(Recs(True{}, k, rel, i, hp, fl, fh), cs), bs} : Kn.At}
      Kn.ask(True{}, Ma.And(Ma.Ge(G.K(i), G.V(G.Ripe())), Ma.Lt(G.K(i), G.V(G.Ent()))), Root.code(i), Ma.End(), c, U32.and(Me.Bit(a), Me.Bit(b)), z, f, range(c, i, ri, en, e1, e2), Equal.trans(Bool, U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0), Bool.and(a, b), True{}, Kn.both(a, b), e),
        Kn.set(c, G.U0(), G.Root(G.K(i)), Link.code(i), u, z, f, root(c, i, ba, h54),
          hold(c1, rel, U32.add(64, U32.shln(i, 1n)), G.K(0), G.Hold(G.K(U32.add(65, U32.shln(i, 1n))), G.K(4), Ask.code(i)), 0, z, f1, er, {==}, ia,
            hold(c2, rel, U32.add(65, U32.shln(i, 1n)), G.K(4), Ask.code(i), 4, z, f2, er, {==}, ib,
              asks(k, n, us1, vs, cs, bs, rel, i, hp, u, fl, fh, fw, f3, ro, o, er, {==}, h16, hl, hh, hw, nl, nh, ek)))))
