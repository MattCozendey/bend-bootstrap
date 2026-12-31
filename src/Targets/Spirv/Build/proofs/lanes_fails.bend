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
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_links.bend as Ln
import ./lanes_steps.bend as Ts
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

# What the records say then
# -------------------------

# each write of cs is a 1 to the memory
def Ones(cs: St.Stores()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, _, x}, rest}:
      K.P2({b == 1 : U32}, K.P2({x == 1 : U32}, Ones(rest)))

# one of them is to the word a
def Among(cs: St.Stores(), +a: U32) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{St.Store{_, j, _}, rest}:
      U32.is_eq(j, a) || Among(rest, a)

def among.if(q: Bool, +cs: St.Stores(), +v: Mm.Buffers, +a: U32, h: {q || Among(cs, a) == True{} : Bool}, next: {Among(cs, a) == True{} : Bool} -> {St.Get(cs, v, 1, a) == Some{1} : Maybe<&2, U32>}) -> {Bool.pick(Maybe<&2, U32>, q, Some{1}, St.Get(cs, v, 1, a)) == Some{1} : Maybe<&2, U32>}:
  match q:
    case True{}:
      {==}
    case False{}:
      next(h)

def among(cs: St.Stores(), +v: Mm.Buffers, +a: U32, o: Ones(cs), h: {Among(cs, a) == True{} : Bool}) -> {St.Get(cs, v, 1, a) == Some{1} : Maybe<&2, U32>}:
  match cs o h:
    case Nil{} _ h:
      K.ff(({St.Get(Nil{}, v, 1, a) == Some{1} : Maybe<&2, U32>}), h)
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{+eb, (+ex, more)} h:
      %Equal.sym(U32, b, 1, eb) : {Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_eq(_, 1), U32.is_eq(j, a)), Some{x}, St.Get(rest, v, 1, a)) == Some{1} : Maybe<&2, U32>}
      %Equal.sym(U32, x, 1, ex) : {Bool.pick(Maybe<&2, U32>, U32.is_eq(j, a), Some{_}, St.Get(rest, v, 1, a)) == Some{1} : Maybe<&2, U32>}
      among.if(U32.is_eq(j, a), rest, v, a, h, g => among(rest, v, a, more, g))

def grow.ones(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), o: Ones(cs)) -> Ones(D.Grow(q, r, b, cs)):
  match q:
    case True{}:
      ({==}, ({==}, o))
    case False{}:
      o

def ones(es: D.Slots(), +i: U32, +cs: St.Stores(), +b: U32, +from: U32, +fc: U32, +ready: U32, o: Ones(cs)) -> Ones(D.Stores(es, i, b, from, fc, ready, cs)):
  match es:
    case Nil{}:
      o
    case Con{D.Slot{+r, +p}, +rest}:
      +q = D.Is.dropped(D.Slot{r, p}, i, from, fc, ready)
      ones(rest, U32.inc(i), D.Grow(q, r, b, cs), b, from, fc, ready, grow.ones(q, r, b, cs, o))

def or.right(q: Bool) -> {q || True{} == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def grow.keeps(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +a: U32, h: {Among(cs, a) == True{} : Bool}) -> {Among(D.Grow(q, r, b, cs), a) == True{} : Bool}:
  match q:
    case True{}:
      %Equal.sym(Bool, Among(cs, a), True{}, h) : {U32.is_eq(D.Place(r, b), a) || _ == True{} : Bool}
      or.right(U32.is_eq(D.Place(r, b), a))
    case False{}:
      h

def keeps.among(es: D.Slots(), +i: U32, +cs: St.Stores(), +b: U32, +from: U32, +fc: U32, +ready: U32, +a: U32, h: {Among(cs, a) == True{} : Bool}) -> {Among(D.Stores(es, i, b, from, fc, ready, cs), a) == True{} : Bool}:
  match es:
    case Nil{}:
      h
    case Con{D.Slot{+r, +p}, +rest}:
      +q = D.Is.dropped(D.Slot{r, p}, i, from, fc, ready)
      keeps.among(rest, U32.inc(i), D.Grow(q, r, b, cs), b, from, fc, ready, a, grow.keeps(q, r, b, cs, a, h))

# the lane drops an entry with the record r
def Drops.some(es: D.Slots(), +i: U32, +from: U32, +fc: U32, +ready: U32, +r: U32) -> Data:
  match es:
    case Nil{}:
      Empty
    case Con{D.Slot{+s, +p}, rest}:
      Either<&2, &2, K.P2({s == r : U32}, {D.Is.dropped(D.Slot{s, p}, i, from, fc, ready) == True{} : Bool}), Drops.some(rest, U32.inc(i), from, fc, ready, r)>

def some.among(es: D.Slots(), +i: U32, +cs: St.Stores(), +b: U32, +from: U32, +fc: U32, +ready: U32, +r: U32, h: Drops.some(es, i, from, fc, ready, r)) -> {Among(D.Stores(es, i, b, from, fc, ready, cs), D.Place(r, b)) == True{} : Bool}:
  match es h:
    case Nil{} e:
      Empty.absurd({Among(cs, D.Place(r, b)) == True{} : Bool}, e)
    case Con{D.Slot{+s, +p}, +rest} Inl{Tuple{+e, +d}}:
      +q = D.Is.dropped(D.Slot{s, p}, i, from, fc, ready)
      keeps.among(rest, U32.inc(i), D.Grow(q, s, b, cs), b, from, fc, ready, D.Place(r, b),
        (%Equal.sym(Bool, q, True{}, d) : {Among(D.Grow(_, s, b, cs), D.Place(r, b)) == True{} : Bool}; %Equal.sym(U32, s, r, e) : {U32.is_eq(D.Place(_, b), D.Place(r, b)) || Among(cs, D.Place(r, b)) == True{} : Bool};
          %Equal.sym(Bool, U32.is_eq(D.Place(r, b), D.Place(r, b)), True{}, Q.eq.same(D.Place(r, b))) : {_ || Among(cs, D.Place(r, b)) == True{} : Bool}; {==}))
    case Con{D.Slot{+s, +p}, +rest} Inr{more}:
      +q = D.Is.dropped(D.Slot{s, p}, i, from, fc, ready)
      some.among(rest, U32.inc(i), D.Grow(q, s, b, cs), b, from, fc, ready, r, more)

# STATEMENT. The record of each entry that it drops says that nobody needs it. The record of its own work is another one
def Dropped.law() -> Type:
  @+v: Mm.Buffers -> @+rl: U32 -> @+id: Nat -> @+b: U32 -> @+fc: U32 -> @+ready: U32 -> @+es: D.Slots() -> @+r: U32 -> D.Rooms(es, 0, b, 0, fc, ready, v) -> Own.room(rl, id, b, v) -> Drops.some(es, 0, 0, fc, ready, r) -> {U32.is_eq(Sy.Note.at(id, b), D.Place(r, b)) == False{} : Bool} ->
    {Me.Read(After(es, rl, id, b, fc, ready, v), 1, D.Place(r, b)) == Some{1} : Maybe<&2, U32>}

def own.there(+rl: U32, +id: Nat, +b: U32, +cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), w: Own.room(rl, id, b, v)) -> St.There(Sy.All(rl, id, b, 3), St.After(cs, v)):
  match w:
    case (i1, (i2, (i3, i4))):
      (St.after.in(cs, v, 0, U32.add(rl, 17), t, i4), (St.after.in(cs, v, 0, U32.add(rl, U32.inc(G.At.echo())), t, i3), (St.after.in(cs, v, 0, U32.add(rl, G.At.echo()), t, i2), (St.after.in(cs, v, 1, Sy.Note.at(id, b), t, i1), Unit{}))))

def dropped() -> Dropped.law():
  +v => +rl => +id => +b => +fc => +ready => +es => +r => +ro => +w => h => +ne =>
    +cs = Dropped(es, b, fc, ready)
    +t = there(es, 0, Nil{}, v, b, 0, fc, ready, Unit{}, ro)
    +a = D.Place(r, b)
    Equal.trans(Maybe<&2, U32>, Me.Read(After(es, rl, id, b, fc, ready, v), 1, a), Me.Read(St.After(cs, v), 1, a), Some{1},
      St.kept(Sy.All(rl, id, b, 3), St.After(cs, v), 1, a, own.there(rl, id, b, cs, v, t, w), (%Equal.sym(Bool, U32.is_eq(Sy.Note.at(id, b), a), False{}, ne) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}; {==})),
      Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, a), St.Get(cs, v, 1, a), Some{1}, St.get(cs, v, 1, a, t), among(cs, v, a, ones(es, 0, Nil{}, b, 0, fc, ready, Unit{}), some.among(es, 0, Nil{}, b, 0, fc, ready, r, h))))

# STATEMENT. Its own record says 3, the lane does nothing, and it will say 3 again in the other bank
def Said.law() -> Type:
  @+v: Mm.Buffers -> @+two: Nat -> @+id: Nat -> @+b: U32 -> @+fc: U32 -> @+ready: U32 -> @+es: D.Slots() -> D.Rooms(es, 0, b, 0, fc, ready, v) -> Own.room(Gr.U(Sl.Slice.links(two)), id, b, v) ->
    K.P2(S.Note.is(After(es, Gr.U(Sl.Slice.links(two)), id, b, fc, ready, v), id, U32.add(2, J.Other(b)), 3), K.P2(S.Link.is(After(es, Gr.U(Sl.Slice.links(two)), id, b, fc, ready, v), two, G.At.echo(), Sy.Back(id, b)),
      K.P2(S.Link.is(After(es, Gr.U(Sl.Slice.links(two)), id, b, fc, ready, v), two, U32.inc(G.At.echo()), 3), S.Link.is(After(es, Gr.U(Sl.Slice.links(two)), id, b, fc, ready, v), two, 17, 0))))

def said() -> Said.law():
  +v => +two => +id => +b => +fc => +ready => +es => +ro => +w =>
    +rl = Gr.U(Sl.Slice.links(two))
    +cs = Dropped(es, b, fc, ready)
    +m = St.After(cs, v)
    +t = own.there(rl, id, b, cs, v, there(es, 0, Nil{}, v, b, 0, fc, ready, Unit{}, ro), w)
    +e = U32.add(rl, G.At.echo())
    +f = U32.add(rl, U32.inc(G.At.echo()))
    +g = U32.add(rl, 17)
    +all = Sy.All(rl, id, b, 3)
    (Sy.got(all, m, 1, Sy.Note.at(id, b), 3, t, Sy.top(1, Sy.Note.at(id, b), 3, Nil{}, m, {==})),
      (Sy.got(all, m, 0, e, Sy.Back(id, b), t, Sy.under(g, 0, e, Sy.Back(id, b), Sy.Three(rl, id, b, 3), m, Ts.far(rl, 17, G.At.echo(), {==}), Sy.under(f, 3, e, Sy.Back(id, b), Sy.Two(rl, id, b, 3), m, Ts.far(rl, U32.inc(G.At.echo()), G.At.echo(), {==}), Sy.top(0, e, Sy.Back(id, b), Sy.One(id, b, 3), m, {==})))),
        (Sy.got(all, m, 0, f, 3, t, Sy.under(g, 0, f, 3, Sy.Three(rl, id, b, 3), m, Ts.far(rl, 17, U32.inc(G.At.echo()), {==}), Sy.top(0, f, 3, Sy.Two(rl, id, b, 3), m, {==}))),
          Sy.got(all, m, 0, g, 0, t, Sy.top(0, g, 0, Sy.Three(rl, id, b, 3), m, {==})))))
