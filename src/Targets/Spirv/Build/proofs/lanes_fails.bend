import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/drops.bend as D
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_say.bend as Sy

# A lane that fails gives its work back
# ======================================
#
# The part of Group.end of ../../Machine/group.bend for a lane that did the work of an offer and has Fail. It drops its entries, has none after that, and says 3 of its own work: there will never be a result. The code is
# the plain one, on the view v of the lane. rl: where its links are; id: the record of its own work; b: the bank of this dispatch; es: the 8 places for entries.

def Ends() -> Sh.Code:
  Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End())))))

def Test() -> Sh.Exp:
  Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)))

def Part() -> Sh.Code:
  G.When(Test(), G.Seq(G.Drops(G.K(0)), Ends()))

def Tail(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, _, d}:
      d
    case d:
      d

def Yes(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case d:
      d

# it comes after Wrong
def part.is() -> {Yes(Tail(G.Group.end())) == Part() : Sh.Code}:
  {==}

# whether the lane fails: fail is Fail, and aside says where the first lane has parked its place
def Fails(+fail: U32, +me: U32, +aside: U32) -> U32:
  U32.and(fail, Me.Bit(U32.is_ne(U32.or(me, aside), 0)))

def Vars() -> Le.Sets():
  [Le.Known{G.Join(), 0}, Le.Known{G.Ripe(), 0}, Le.Known{G.Fc(), 0}, Le.Known{G.Ent(), 0}, Le.Known{G.T2(), 0}]

def Dropped(+es: D.Slots(), +b: U32, +fc: U32, +ready: U32) -> St.Stores():
  D.Stores(es, 0, b, 0, fc, ready, Nil{})

def After(+es: D.Slots(), +rl: U32, +id: Nat, +b: U32, +fc: U32, +ready: U32, +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Sy.All(rl, id, b, 3), St.After(Dropped(es, b, fc, ready), v))

# the words that the lane writes for its own work are there
def Own.room(+rl: U32, +id: Nat, +b: U32, +v: Mm.Buffers) -> Data:
  K.P2(W.In(v, 1, Sy.Note.at(id, b)), K.P2(W.In(v, 0, U32.add(rl, G.At.echo())), K.P2(W.In(v, 0, U32.add(rl, U32.inc(G.At.echo()))), W.In(v, 0, U32.add(rl, 17)))))

def Known(+vs: List<&2, U32>, +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32) -> Data:
  K.P2(S.Vars.has(vs, G.Rel(), rl), K.P2(S.Vars.has(vs, G.Bank(), b), K.P2(S.Vars.has(vs, G.Fc(), fc), K.P2(S.Vars.has(vs, G.Ready(), ready), K.P2(S.Vars.has(vs, G.Fail(), fail), K.P2(S.Vars.has(vs, G.Me(), me), S.Vars.has(vs, G.Aside(), aside)))))))

# STATEMENT. All that it writes is in After: each other word of the view stays
def Fails.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+rl: U32 -> @+id: Nat -> @+b: U32 -> @+fc: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+es: D.Slots() ->
    {U32.is_ne(Fails(fail, me, aside), 0) == True{} : Bool} -> Le.Room(vs) -> Known(vs, rl, b, fc, ready, fail, me, aside) -> {List.length(&2, D.Slot, es) == 8n : Nat} -> D.Slots.at(es, 0, v, rl) -> D.Rooms(es, 0, b, 0, fc, ready, v) ->
      {Me.Read(v, 0, U32.add(rl, G.At.own())) == Some{S.Bytes(id)} : Maybe<&2, U32>} -> {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool} -> Own.room(rl, id, b, v) ->
        J.Runs(Part(), vs, v, Le.Puts(Vars(), vs), After(es, rl, id, b, fc, ready, v))

# STATEMENT. Another lane goes on
def Keeps.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+rl: U32 -> @+b: U32 -> @+fc: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> {U32.is_ne(Fails(fail, me, aside), 0) == False{} : Bool} -> Known(vs, rl, b, fc, ready, fail, me, aside) -> J.Runs(Part(), vs, v, vs, v)

# Its proof
# ---------

def test(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, k: Known(vs, rl, b, fc, ready, fail, me, aside)) -> R.Is(Test(), vs, v, Fails(fail, me, aside)):
  match k:
    case (_, (_, (_, (_, (hf, (hm, ha)))))):
      R.bin(Sh.Bin.and{}, G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)), vs, v, fail, Me.Bit(U32.is_ne(U32.or(me, aside), 0)), Fails(fail, me, aside), hf, R.bin(Sh.Bin.ne{}, G.Lent(), G.K(0), vs, v, U32.or(me, aside), 0, Me.Bit(U32.is_ne(U32.or(me, aside), 0)), R.bin(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), vs, v, me, aside, U32.or(me, aside), hm, ha, {==}), {==}, {==}), {==})

def T2.vars(+vs: List<&2, U32>) -> List<&2, U32>:
  Le.Puts([Le.Known{G.T2(), 0}], vs)

def reads(+vs: List<&2, U32>, +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +r: Le.Room(vs), k: Known(vs, rl, b, fc, ready, fail, me, aside)) -> D.Reads(T2.vars(vs), rl, b, 0, fc, ready):
  match k:
    case (hr, (hb, (hf, (hy, _)))):
      +us = {[Le.Known{G.T2(), 0}] : Le.Sets()}
      (Le.knows(us, vs, G.Rel(), rl, r, {==}, hr), (Le.knows(us, vs, G.Bank(), b, r, {==}, hb), (Le.knows(us, vs, G.T2(), 0, r, {==}, {==}), (Le.knows(us, vs, G.Fc(), fc, r, {==}, hf), Le.knows(us, vs, G.Ready(), ready, r, {==}, hy)))))

def later(+vs: List<&2, U32>, +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +r: Le.Room(vs), k: Known(vs, rl, b, fc, ready, fail, me, aside)) -> Sy.Reads(Le.Puts(Vars(), vs), rl, b):
  match k:
    case (hr, (hb, _)):
      (Le.knows(Vars(), vs, G.Rel(), rl, r, {==}, hr), Le.knows(Vars(), vs, G.Bank(), b, r, {==}, hb))

def there(es: D.Slots(), +i: U32, +cs: St.Stores(), +v: Mm.Buffers, +b: U32, +from: U32, +fc: U32, +ready: U32, +t: St.There(cs, v), ro: D.Rooms(es, i, b, from, fc, ready, v)) -> St.There(D.Stores(es, i, b, from, fc, ready, cs), v):
  match es ro:
    case Nil{} _:
      t
    case Con{D.Slot{+r, +p}, +rest} Tuple{hi, ro}:
      +q = D.Is.dropped(D.Slot{r, p}, i, from, fc, ready)
      there(rest, U32.inc(i), D.Grow(q, r, b, cs), v, b, from, fc, ready, D.grow.there(q, r, b, cs, v, t, hi), ro)

def out(es: D.Slots(), +i: U32, +cs: St.Stores(), +b: U32, +from: U32, +fc: U32, +ready: U32, +o: D.Outside(cs)) -> D.Outside(D.Stores(es, i, b, from, fc, ready, cs)):
  match es:
    case Nil{}:
      o
    case Con{D.Slot{+r, +p}, +rest}:
      +q = D.Is.dropped(D.Slot{r, p}, i, from, fc, ready)
      out(rest, U32.inc(i), D.Grow(q, r, b, cs), b, from, fc, ready, D.grow.out(q, r, b, cs, o))

def looped(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +b: U32, +fc: U32, +ready: U32, +es: D.Slots(), +h: D.Reads(T2.vars(vs), rl, b, 0, fc, ready), +n: {List.length(&2, D.Slot, es) == 8n : Nat}, sl: D.Slots.at(es, 0, v, rl), ro: D.Rooms(es, 0, b, 0, fc, ready, v)) ->
    {R.Run(D.Loop(8n, 0), 0, 0, T2.vars(vs), v) == Some{Me.St{T2.vars(vs), St.After(Dropped(es, b, fc, ready), v)}} : R.End()}:
  %n : {R.Run(D.Loop(_, 0), 0, 0, T2.vars(vs), v) == Some{Me.St{T2.vars(vs), St.After(Dropped(es, b, fc, ready), v)}} : R.End()}
  D.loop(es, 0, Nil{}, T2.vars(vs), v, rl, b, 0, fc, ready, h, Unit{}, Unit{}, sl, ro, (%Equal.sym(Nat, List.length(&2, D.Slot, es), 8n, n) : D.Shifts(_, 0, ready); D.shifts(ready)))

def says(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +id: Nat, +b: U32, +cs: St.Stores(), +t: St.There(cs, v), +o: D.Outside(cs), +k: Sy.Reads(vs, rl, b), ho: {Me.Read(v, 0, U32.add(rl, G.At.own())) == Some{S.Bytes(id)} : Maybe<&2, U32>}, +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, w: Own.room(rl, id, b, v)) ->
    J.Runs(G.Say(Ma.K(3), Ma.End()), vs, St.After(cs, v), vs, St.After(Sy.All(rl, id, b, 3), St.After(cs, v))):
  match w:
    case (i1, (i2, (i3, i4))):
      Sy.run(vs, St.After(cs, v), rl, id, b, 3, k, f, D.stays(cs, v, U32.add(rl, G.At.own()), S.Bytes(id), t, o, ho), St.after.in(cs, v, 1, Sy.Note.at(id, b), t, i1), St.after.in(cs, v, 0, U32.add(rl, G.At.echo()), t, i2), St.after.in(cs, v, 0, U32.add(rl, U32.inc(G.At.echo())), t, i3), St.after.in(cs, v, 0, U32.add(rl, 17), t, i4))

def fails() -> Fails.law():
  +vs => +v => +rl => +id => +b => +fc => +ready => +fail => +me => +aside => +es => +q => +r => +k => +n => +sl => +ro => +ho => +f => +w =>
    +cs = Dropped(es, b, fc, ready)
    +m = St.After(cs, v)
    +end = {Some{Me.St{Le.Puts(Vars(), vs), After(es, rl, id, b, fc, ready, v)}} : R.End()}
    +lo = looped(vs, v, rl, b, fc, ready, es, reads(vs, rl, b, fc, ready, fail, me, aside, r, k), n, sl, ro)
    +sa = says(Le.Puts(Vars(), vs), v, rl, id, b, cs, there(es, 0, Nil{}, v, b, 0, fc, ready, Unit{}, ro), out(es, 0, Nil{}, b, 0, fc, ready, Unit{}), later(vs, rl, b, fc, ready, fail, me, aside, r, k), ho, f, w)
    R.if.yes(z => {z == end : R.End()}, Test(), G.Seq(G.Drops(G.K(0)), Ends()), Ma.End(), Ma.End(), 0, 0, vs, v, Fails(fail, me, aside), test(vs, v, rl, b, fc, ready, fail, me, aside, k), q,
      R.if.yes(z => {R.Then(z, Ma.End(), 0, 0) == end : R.End()}, G.K(1), G.Drops(G.K(0)), Ma.End(), Ends(), 0, 0, vs, v, 1, {==}, {==},
        (%Equal.sym(R.End(), R.Run(D.Loop(8n, 0), 0, 0, T2.vars(vs), v), Some{Me.St{T2.vars(vs), m}}, lo) : {R.Then(R.Then(_, Ends(), 0, 0), Ma.End(), 0, 0) == end : R.End()};
         %Equal.sym(R.End(), R.Run(G.Say(Ma.K(3), Ma.End()), 0, 0, Le.Puts(Vars(), vs), m), end, sa) : {R.Then(_, Ma.End(), 0, 0) == end : R.End()}; {==})))

def keeps() -> Keeps.law():
  +vs => +v => +rl => +b => +fc => +ready => +fail => +me => +aside => +q => +k =>
    R.if.no(z => {z == Some{Me.St{vs, v}} : R.End()}, Test(), G.Seq(G.Drops(G.K(0)), Ends()), Ma.End(), Ma.End(), 0, 0, vs, v, Fails(fail, me, aside), test(vs, v, rl, b, fc, ready, fail, me, aside, k), q, {==})
