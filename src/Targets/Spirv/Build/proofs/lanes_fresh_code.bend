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

# the half of a word of the memory that says which pieces of its queue a host has seen
def Bells.place(+lo: U32) -> U32:
  U32.sub(O.Right(U32.add(lo, G.Start.bytes()), 2n), 1)

def Placed(+lo: U32, cs: St.Stores()) -> St.Stores():
  Con{St.Store{0, 50, U32.add(lo, U32.sub(G.Helper.old(), 512))}, Con{St.Store{0, 42, U32.add(lo, G.Helper.old())}, Con{St.Store{1, Bells.place(lo), 0}, Con{St.Store{1, Count.place(lo), 0}, Con{St.Store{0, 54, U32.add(lo, G.Start.bytes())}, Con{St.Store{0, 40, U32.add(lo, G.Start.bytes())}, cs}}}}}}

def Freshed(+lo: U32, +pc: U32, +rel: U32, +e: U32) -> St.Stores():
  Ended(lo, pc, Placed(lo, Marked(rel, e)))

def End.code() -> Sh.Code:
  Ma.Put(0, G.K(28), Ma.Add(G.V(G.Lo()), Ma.Shl(G.V(G.Piece()), 16)), Ma.End())

def Place.code() -> Sh.Code:
  Ma.Put(0, G.K(G.Reg.start()), Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), Ma.Put(0, G.K(G.Reg.base()), Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), Ma.Put(1, Ma.Sub(Ma.Shr(Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), 2), G.K(1919)), G.K(0), Ma.Put(1, Ma.Sub(Ma.Shr(Ma.Add(G.V(G.Lo()), G.K(G.Start.bytes())), 2), G.K(1)), G.K(0),
    Ma.Put(0, G.K(G.Reg.old()), Ma.Add(G.V(G.Lo()), G.K(G.Helper.old())), Ma.Put(0, G.K(G.Reg.lim()), Ma.Add(G.V(G.Lo()), G.K(U32.sub(G.Helper.old(), 512))), Ma.End()))))))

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
  (_, (+t7, (+t6, (+t5, (+t4, (+t3, (+t2, (+t1, _)))))))) = t
  +us = Known(lo, pc, rel)
  +vz = Le.Puts(us, vs)
  +q = Ma.Eq(G.Made(), G.K(0))
  +cs = Placed(lo, Marked(rel, e))
  +tc = {(t7, (t6, (t5, (t4, (t3, (t2, (t1, Unit{}))))))) : St.There(cs, bs)}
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

# What Clean starts from
# ----------------------

# a slice that no work has used: the high halves of its registers are 0
def Blank(+n: Lr.Nums, +bs: Mm.Buffers, +next: Nt.Wd) -> Data:
  K.P2(Ls.Has(n, next, bs, 0, 15n), K.P2(Ls.Has(n, Nt.Wd.num{0n}, bs, 0, 22n), K.P2(K.P2(Cc.Read(bs, 17, 0), K.P2(Cc.Read(bs, 19, 0), K.P2(Cc.Read(bs, 21, 0), K.P2(Cc.Read(bs, 23, 0), K.P2(Cc.Read(bs, 25, 0), Cc.Read(bs, 27, 0)))))),
    K.P2(Cc.Read(bs, 29, 0), K.P2(Cc.Read(bs, 41, 0), K.P2(Cc.Read(bs, 43, 0), K.P2(Cc.Read(bs, 51, 0), Cc.Read(bs, 55, 0))))))))

# the words that a lane without the program never writes are 0: the return word of the frame 0 of its machine (64, 65), the high half of the word 56, and the registers for the pages of the host (32 to 39)
def Clear(+bs: Mm.Buffers) -> Data:
  K.P2(Cc.Read(bs, 57, 0), K.P2(Cc.Read(bs, 64, 0), K.P2(Cc.Read(bs, 65, 0), K.P2(Cc.Read(bs, 32, 0), K.P2(Cc.Read(bs, 33, 0), K.P2(Cc.Read(bs, 34, 0), K.P2(Cc.Read(bs, 35, 0), K.P2(Cc.Read(bs, 36, 0), K.P2(Cc.Read(bs, 37, 0), K.P2(Cc.Read(bs, 38, 0), Cc.Read(bs, 39, 0)))))))))))

# the slice of a helper, in any state between two turns
def Helper(+n: Lr.Nums, +bs: Mm.Buffers) -> Data:
  K.P2(Blank(n, bs, Nt.Wd.raw{Nil{}}), Clear(bs))

# the numbers of the machine are those of the layout: s words before the first nursery, o up to the old space, q up to the end of the room, j in a piece
def Sizes(+s: Nat, +o: Nat, +q: Nat, +j: Nat, +pc: U32) -> Data:
  K.P2({Cd.Low8(s) == G.Start.bytes() : U32}, K.P2({Cd.Low8(o) == G.Helper.old() : U32}, K.P2({Cd.Low8(q) == U32.sub(G.Helper.old(), 512) : U32}, {Cd.Low8(j) == O.Left(pc, 16n) : U32})))

def place.low(+b: Nat, +s: Nat, +x: U32, e: {Cd.Low8(s) == x : U32}) -> {Some{U32.add(Cd.Low8(b), x)} == Some{Cd.Low8(Nat.add(s, b))} : Maybe<&2, U32>}:
  %e : {Some{U32.add(Cd.Low8(b), _)} == Some{Cd.Low8(Nat.add(s, b))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, U32.add(Cd.Low8(b), Cd.Low8(s)), Cd.Low8(Nat.add(s, b)), Ce.low8.add(b, s))

# only the word that says for which epoch the piece is made is past the registers
def skip(+lo: U32, +pc: U32, +rel: U32, +e: U32, +bs: Mm.Buffers, +i: U32, +x: U32, h64: {U32.is_le(64, U32.add(rel, G.At.made())) == True{} : Bool}, low: {U32.is_le(64, i) == False{} : Bool}, h: Cc.Read(bs, i, x)) -> {St.Get(Marked(rel, e), bs, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.made()), i), False{}, Cc.far(U32.add(rel, G.At.made()), i, h64, low)) : {Bool.pick(Maybe<&2, U32>, _, Some{U32.add(e, 1)}, Me.Read(bs, 0, i)) == Some{x} : Maybe<&2, U32>}
  h

def not.far(+rel: U32, +e: U32, +i: U32, h64: {U32.is_le(64, U32.add(rel, G.At.made())) == True{} : Bool}, low: {U32.is_le(64, i) == False{} : Bool}) -> {St.Not(Marked(rel, e), 0, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.add(rel, G.At.made()), i), False{}, Cc.far(U32.add(rel, G.At.made()), i, h64, low)) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

# LAW: the first work of a lane in its piece, which starts at the word b, leaves the places of that piece
def fresh.idle(+n: Lr.Nums, +bs: Mm.Buffers, +pc: U32, +rel: U32, +e: U32, +b: Nat, +s: Nat, +o: Nat, +q: Nat, +j: Nat, +next: Nt.Wd, +t: St.There(Freshed(Cd.Low8(b), pc, rel, e), bs), +f: {U32.is_le(64, U32.add(rel, G.At.made())) == True{} : Bool},
  z: Sizes(s, o, q, j, pc), blank: Blank(n, bs, next)) -> Cc.Idle(n, St.After(Freshed(Cd.Low8(b), pc, rel, e), bs), Nat.add(s, b), Nat.add(q, b), Nat.add(s, b), Nat.add(o, b), Nat.add(j, b), next):
  (+z1, (+z2, (+z3, +z4))) = z
  (nx, (ze, ((+h17, (+h19, (+h21, (_, (+h25, _))))), (+h29, (+h41, (+h43, (+h51, +h55))))))) = blank
  +lo = Cd.Low8(b)
  +cs = Freshed(lo, pc, rel, e)
  +ds = St.After(cs, bs)
  (((Cc.now(cs, bs, 40, Cd.Low8(Nat.add(s, b)), t, place.low(b, s, G.Start.bytes(), z1)), Cc.now(cs, bs, 41, 0, t, skip(lo, pc, rel, e, bs, 41, 0, f, {==}, h41))),
    ((Cc.now(cs, bs, 50, Cd.Low8(Nat.add(q, b)), t, place.low(b, q, U32.sub(G.Helper.old(), 512), z3)), Cc.now(cs, bs, 51, 0, t, skip(lo, pc, rel, e, bs, 51, 0, f, {==}, h51))),
    ((Cc.now(cs, bs, 54, Cd.Low8(Nat.add(s, b)), t, place.low(b, s, G.Start.bytes(), z1)), Cc.now(cs, bs, 55, 0, t, skip(lo, pc, rel, e, bs, 55, 0, f, {==}, h55))),
    ((Cc.now(cs, bs, 42, Cd.Low8(Nat.add(o, b)), t, place.low(b, o, G.Helper.old(), z2)), Cc.now(cs, bs, 43, 0, t, skip(lo, pc, rel, e, bs, 43, 0, f, {==}, h43))),
    (Cc.now(cs, bs, 28, Cd.Low8(Nat.add(j, b)), t, place.low(b, j, O.Left(pc, 16n), z4)), Cc.now(cs, bs, 29, 0, t, skip(lo, pc, rel, e, bs, 29, 0, f, {==}, h29))))))),
    (Cc.has.kept(n, next, bs, ds, 15n, St.kept(cs, bs, 0, 30, t, not.far(rel, e, 30, f, {==})), St.kept(cs, bs, 0, 31, t, not.far(rel, e, 31, f, {==})), nx), (Cc.has.kept(n, Nt.Wd.num{0n}, bs, ds, 22n, St.kept(cs, bs, 0, 44, t, not.far(rel, e, 44, f, {==})), St.kept(cs, bs, 0, 45, t, not.far(rel, e, 45, f, {==})), ze),
    (Cc.now(cs, bs, 17, 0, t, skip(lo, pc, rel, e, bs, 17, 0, f, {==}, h17)),
    (Cc.now(cs, bs, 19, 0, t, skip(lo, pc, rel, e, bs, 19, 0, f, {==}, h19)),
    (Cc.now(cs, bs, 21, 0, t, skip(lo, pc, rel, e, bs, 21, 0, f, {==}, h21)),
    Cc.now(cs, bs, 25, 0, t, skip(lo, pc, rel, e, bs, 25, 0, f, {==}, h25))))))))
