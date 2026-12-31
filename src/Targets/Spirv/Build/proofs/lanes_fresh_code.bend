# lanes: what the code of Fresh does
# ==================================
#
# Fresh of ../../Machine/group.bend: the first work of a lane in an epoch takes the piece that starts at the address lo. After it the lane has the places of
# lanes_clean.bend, Piece.space, and Clean (lanes_clean_code.bend) goes on from there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/cells.bend as Ce
import ./lanes_clean.bend as Cl
import ./lanes_clean_code.bend as Cc

# the variables that Fresh reads
def Known(+lo: U32, +pc: U32, +rel: U32) -> Le.Sets():
  [Le.Known{G.Lo(), lo}, Le.Known{G.Piece(), pc}, Le.Known{G.Rel(), rel}]

# the end of the memory of the lane, which each work says again
def Ended(+lo: U32, +pc: U32, cs: St.Stores()) -> St.Stores():
  Con{St.Store{0, 28, U32.add(lo, O.Left(pc, 16n))}, cs}

# the epoch e: the piece is made for e + 1
def Marked(+rel: U32, +e: U32) -> St.Stores():
  [St.Store{0, U32.add(rel, G.At.made()), U32.add(e, 1)}]

# the half of a word of the memory that says how many frames are watched
def Count.place(+lo: U32) -> U32:
  U32.sub(O.Right(U32.add(lo, G.Start.bytes()), 2n), 1919)

def Placed(+lo: U32, cs: St.Stores()) -> St.Stores():
  Con{St.Store{0, 50, U32.add(lo, U32.sub(G.Helper.old(), 512))}, Con{St.Store{0, 42, U32.add(lo, G.Helper.old())}, Con{St.Store{1, Count.place(lo), 0}, Con{St.Store{0, 54, U32.add(lo, G.Start.bytes())}, Con{St.Store{0, 40, U32.add(lo, G.Start.bytes())}, cs}}}}}

def Freshed(+lo: U32, +pc: U32, +rel: U32, +e: U32) -> St.Stores():
  Ended(lo, pc, Placed(lo, Marked(rel, e)))

def End.code() -> Sh.Code:
  Ma.Put(0, G.K(28), Ma.Add(G.V(G.Lo()), Ma.Shl(G.V(G.Piece()), 16)), Ma.End())

def Place.code() -> Sh.Code:
  Ma.Put(0, G.K(G.Reg.start()), Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), Ma.Put(0, G.K(G.Reg.base()), Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), Ma.Put(1, Ma.Sub(Ma.Shr(Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), 2), G.K(1919)), G.K(0),
    Ma.Put(0, G.K(G.Reg.old()), Ma.Add(G.V(G.Lo()), G.K(G.Helper.old())), Ma.Put(0, G.K(G.Reg.lim()), Ma.Add(G.V(G.Lo()), G.K(U32.sub(G.Helper.old(), 512))), Ma.End())))))

def Make.code() -> Sh.Code:
  G.Hold(G.K(G.At.made()), Ma.Add(G.M(G.K(G.At.epoch())), G.K(1)), Place.code())

# whether the piece is not made yet in this epoch
def Asks(+m: U32, +e: U32) -> U32:
  Me.Bit(U32.is_eq(Me.Bit(U32.is_eq(m, U32.add(e, 1))), 0))

def asks(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lo: U32, +pc: U32, +rel: U32, +m: U32, +e: U32, hm: Cc.Read(bs, U32.add(rel, G.At.made()), m), he: Cc.Read(bs, U32.add(rel, G.At.epoch()), e)) ->
  {Ro.Ev(Ma.Eq(G.Made(), G.K(0)), n, Known(lo, pc, rel), vs, Nil{}, bs) == Some{Asks(m, e)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(rel, G.At.made())), Some{m}, hm) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.Read(bs, 0, U32.add(rel, G.At.epoch())), +c => Maybe.bind(&2, U32, U32, Some{1}, d => Me.Bin.eval(Sh.Bin.add{}, c, d))), b => Me.Bin.eval(Sh.Bin.eq{}, a, b))),
      +a => Maybe.bind(&2, U32, U32, Some{0}, b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == Some{Asks(m, e)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(rel, G.At.epoch())), Some{e}, he) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Some{1}, d => Me.Bin.eval(Sh.Bin.add{}, c, d))), b => Me.Bin.eval(Sh.Bin.eq{}, m, b)),
      +a => Maybe.bind(&2, U32, U32, Some{0}, b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == Some{Asks(m, e)} : Maybe<&2, U32>}
  {==}

def epoch.next(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lo: U32, +pc: U32, +rel: U32, +e: U32, he: Cc.Read(bs, U32.add(rel, G.At.epoch()), e)) ->
  {Ro.Ev(Ma.Add(G.M(G.K(G.At.epoch())), G.K(1)), n, Known(lo, pc, rel), vs, Nil{}, bs) == Some{U32.add(e, 1)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(rel, G.At.epoch())), Some{e}, he) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Some{1}, d => Me.Bin.eval(Sh.Bin.add{}, c, d))) == Some{U32.add(e, 1)} : Maybe<&2, U32>}
  {==}

def asks.yes(+m: U32, +e: U32, h: {U32.is_eq(m, U32.add(e, 1)) == False{} : Bool}) -> {U32.is_ne(Asks(m, e), 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(m, U32.add(e, 1)), False{}, h) : {U32.is_ne(Me.Bit(U32.is_eq(Me.Bit(_), 0)), 0) == True{} : Bool}
  {==}

def asks.no(+m: U32, +e: U32, h: {U32.is_eq(m, U32.add(e, 1)) == True{} : Bool}) -> {U32.is_ne(Asks(m, e), 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(m, U32.add(e, 1)), True{}, h) : {U32.is_ne(Me.Bit(U32.is_eq(Me.Bit(_), 0)), 0) == False{} : Bool}
  {==}

def Done(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Some{Me.St{Le.Puts(us, vs), St.After(cs, bs)}}

# the first part has ended with the words cs
def ended(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lo: U32, +pc: U32, +rel: U32, +cs: St.Stores(), +r: Le.Room(vs), +t: St.There(Ended(lo, pc, cs), bs), +t0: St.There(cs, bs),
  h: {Me.Code.run(G.When(Ma.Eq(G.Made(), G.K(0)), Make.code()), n, 0, 0, Le.Puts(Known(lo, pc, rel), vs), bs) == Done(Known(lo, pc, rel), vs, cs, bs) : Maybe<&2, Me.St>}) ->
  {Me.Code.run(G.Fresh(), n, 0, 0, Le.Puts(Known(lo, pc, rel), vs), bs) == Done(Known(lo, pc, rel), vs, Ended(lo, pc, cs), bs) : Maybe<&2, Me.St>}:
  +us = Known(lo, pc, rel)
  +vz = Le.Puts(us, vs)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Fresh(), n, 0, 0, vz, bs), Me.Code.run(End.code(), n, 0, 0, vz, St.After(cs, bs)), Done(us, vs, Ended(lo, pc, cs), bs),
    Ro.seq(1, G.When(Ma.Eq(G.Made(), G.K(0)), Make.code()), Ma.End(), End.code(), n, vz, bs, vz, St.After(cs, bs), {==}, h),
    Ro.row(End.code(), n, us, vs, cs, bs, Ro.Env{us, Ended(lo, pc, cs)}, r, {==}, {==}, t, {==}))

# LAW: the first work of the lane in the epoch e
def fresh.first(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lo: U32, +pc: U32, +rel: U32, +m: U32, +e: U32, +r: Le.Room(vs), +t: St.There(Freshed(lo, pc, rel, e), bs), hm: Cc.Read(bs, U32.add(rel, G.At.made()), m), +he: Cc.Read(bs, U32.add(rel, G.At.epoch()), e),
  ne: {U32.is_eq(m, U32.add(e, 1)) == False{} : Bool}) -> {Me.Code.run(G.Fresh(), n, 0, 0, Le.Puts(Known(lo, pc, rel), vs), bs) == Done(Known(lo, pc, rel), vs, Freshed(lo, pc, rel, e), bs) : Maybe<&2, Me.St>}:
  (_, (+t6, (+t5, (+t4, (+t3, (+t2, (+t1, _))))))) = t
  +us = Known(lo, pc, rel)
  +vz = Le.Puts(us, vs)
  +q = Ma.Eq(G.Made(), G.K(0))
  +cs = Placed(lo, Marked(rel, e))
  +tc = {(t6, (t5, (t4, (t3, (t2, (t1, Unit{})))))) : St.There(cs, bs)}
  +run = {Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Make.code(), n, 0, 0, vz, bs), Me.Code.run(Place.code(), n, 0, 0, vz, St.After(Marked(rel, e), bs)), Done(us, vs, cs, bs),
    Ro.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.made())), Ma.Add(G.M(G.K(G.At.epoch())), G.K(1)), Place.code(), n, us, vs, Nil{}, bs, U32.add(rel, G.At.made()), U32.add(e, 1), r, {==}, Unit{}, {==}, epoch.next(n, vs, bs, lo, pc, rel, e, he), t1),
    Ro.row(Place.code(), n, us, vs, Marked(rel, e), bs, Ro.Env{us, cs}, r, {==}, {==}, tc, {==})) : {Me.Code.run(Make.code(), n, 0, 0, vz, bs) == Done(us, vs, cs, bs) : Maybe<&2, Me.St>}}
  ended(n, vs, bs, lo, pc, rel, cs, r, t, tc, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.When(q, Make.code()), n, 0, 0, vz, bs), Me.St.then(Me.Code.run(Make.code(), n, 0, 0, vz, bs), ws => ds => Me.Code.run(Ma.End(), n, 0, 0, ws, ds)), Done(us, vs, cs, bs),
    Ro.ask(True{}, q, Make.code(), Ma.End(), Ma.End(), n, us, vs, Nil{}, bs, Asks(m, e), r, {==}, Unit{}, asks(n, vs, bs, lo, pc, rel, m, e, hm, he), asks.yes(m, e, ne)),
    Ro.step(Make.code(), Ma.End(), n, vz, bs, vz, St.After(cs, bs), run)))

# LAW: a later one, when the piece is made
def fresh.later(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lo: U32, +pc: U32, +rel: U32, +m: U32, +e: U32, +r: Le.Room(vs), +t: St.There(Ended(lo, pc, Nil{}), bs), hm: Cc.Read(bs, U32.add(rel, G.At.made()), m), he: Cc.Read(bs, U32.add(rel, G.At.epoch()), e),
  eq: {U32.is_eq(m, U32.add(e, 1)) == True{} : Bool}) -> {Me.Code.run(G.Fresh(), n, 0, 0, Le.Puts(Known(lo, pc, rel), vs), bs) == Done(Known(lo, pc, rel), vs, Ended(lo, pc, Nil{}), bs) : Maybe<&2, Me.St>}:
  +us = Known(lo, pc, rel)
  ended(n, vs, bs, lo, pc, rel, Nil{}, r, t, Unit{},
    Ro.ask(False{}, Ma.Eq(G.Made(), G.K(0)), Make.code(), Ma.End(), Ma.End(), n, us, vs, Nil{}, bs, Asks(m, e), r, {==}, Unit{}, asks(n, vs, bs, lo, pc, rel, m, e, hm, he), asks.no(m, e, eq)))
