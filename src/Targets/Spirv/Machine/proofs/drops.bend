import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./operand.bend as O
import ./run.bend as R
import ./writes.bend as W
import ./stores.bend as St

# A lane drops entries that nobody will ask for again
# =====================================================
#
# Drops: each entry from a number on, but not the own work (phase 3), whose offer has a record and no result yet, says in the word 9 + bank of its record that nobody needs it. The bank is the one that the next dispatch
# reads. The writes are a list (./stores.bend), so each other word is as it was. rl: where the links are.

type Slot is Data:
  Slot{r: U32, p: U32}

def Slots() -> Data:
  List<&2, Slot>

def Vals() -> Data:
  List<&2, U32>

def Done(+ready: U32, +i: U32) -> U32:
  U32.and(O.Right(ready, U32.to_nat(U32.and(i, 31))), 1)

# whether it drops the entry i. from: the first number; fc: how many entries are offered
def Is.dropped(+e: Slot, +i: U32, +from: U32, +fc: U32, +ready: U32) -> Bool:
  match e:
    case Slot{r, p}:
      (U32.is_ge(i, from) && U32.is_lt(i, fc)) && (U32.is_ne(p, 3) && (U32.is_ne(r, 0) && U32.is_eq(Done(ready, i), 0)))

# the word of the record r that the next dispatch reads. b: the bank of this one
def Place(+r: U32, +b: U32) -> U32:
  U32.add(O.Right(r, 2n), U32.add(9, U32.xor(b, 1)))

def Grow(q: Bool, +r: U32, +b: U32, +cs: St.Stores()) -> St.Stores():
  match q:
    case True{}:
      Con{St.Store{1, Place(r, b), 1}, cs}
    case False{}:
      cs

# the writes for es, the first of which has the number i, after those of cs
def Stores(es: Slots(), +i: U32, +b: U32, +from: U32, +fc: U32, +ready: U32, +cs: St.Stores()) -> St.Stores():
  match es:
    case Nil{}:
      cs
    case Con{Slot{+r, +p}, rest}:
      Stores(rest, U32.inc(i), b, from, fc, ready, Grow(Is.dropped(Slot{r, p}, i, from, fc, ready), r, b, cs))

# the links have the entries
def Slots.at(es: Slots(), +i: U32, +v: Mm.Buffers, +rl: U32) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Slot{+r, +p}, rest}:
      K.P2(K.P2({Me.Read(v, 0, U32.add(rl, U32.add(64, U32.shln(i, 1n)))) == Some{r} : Maybe<&2, U32>}, {Me.Read(v, 0, U32.add(rl, U32.add(65, U32.shln(i, 1n)))) == Some{p} : Maybe<&2, U32>}), Slots.at(rest, U32.inc(i), v, rl))

def When.in(q: Bool, +v: Mm.Buffers, +a: U32) -> Data:
  match q:
    case True{}:
      W.In(v, 1, a)
    case False{}:
      Unit

# the memory has each record
def Rooms(es: Slots(), +i: U32, +b: U32, +from: U32, +fc: U32, +ready: U32, +v: Mm.Buffers) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Slot{+r, +p}, rest}:
      K.P2(When.in(Is.dropped(Slot{r, p}, i, from, fc, ready), v, Place(r, b)), Rooms(rest, U32.inc(i), b, from, fc, ready, v))

# how the machine shifts by the number i: nothing to say for a number that is written down
def Shifts(n: Nat, +i: U32, +ready: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(K.P2({Me.Bin.eval(Sh.Bin.shl{}, i, 1) == Some{U32.shln(i, 1n)} : Maybe<&2, U32>}, {Me.Bin.eval(Sh.Bin.shr{}, ready, U32.and(i, 31)) == Some{O.Right(ready, U32.to_nat(U32.and(i, 31)))} : Maybe<&2, U32>}), Shifts(p, U32.inc(i), ready))

def Reads(+ws: Vals(), +rl: U32, +b: U32, +from: U32, +fc: U32, +ready: U32) -> Data:
  K.P2({Me.At(U32, ws, G.Rel(), 0) == Some{rl} : Maybe<&2, U32>}, K.P2({Me.At(U32, ws, G.Bank(), 0) == Some{b} : Maybe<&2, U32>}, K.P2({Me.At(U32, ws, G.T2(), 0) == Some{from} : Maybe<&2, U32>}, K.P2({Me.At(U32, ws, G.Fc(), 0) == Some{fc} : Maybe<&2, U32>}, {Me.At(U32, ws, G.Ready(), 0) == Some{ready} : Maybe<&2, U32>}))))

# The code
# --------

def T1(+i: U32) -> Sh.Exp:
  Ma.And(Ma.Ge(G.K(i), G.V(G.T2())), Ma.Lt(G.K(i), G.V(G.Fc())))

def T2(+i: U32) -> Sh.Exp:
  Ma.And(Ma.Ne(G.Entry.phase(G.K(i)), G.K(3)), Ma.And(Ma.Ne(G.Entry.rec(G.K(i)), G.K(0)), Ma.Eq(G.Entry.done(G.K(i)), G.K(0))))

def To(+i: U32) -> Sh.Exp:
  Ma.Add(Ma.Shr(G.Entry.rec(G.K(i)), 2), Ma.Add(G.K(9), G.Later()))

def One(+i: U32) -> Sh.Code:
  G.When(T1(i), G.When(T2(i), Ma.Put(1, To(i), G.K(1), Ma.End())))

def Loop(n: Nat, +i: U32) -> Sh.Code:
  G.Each(~(i => One(i)), n, i)

def drops.is(+e: Sh.Exp) -> {G.Drops(e) == Ma.Let(G.T2(), e, Loop(8n, 0)) : Sh.Code}:
  {==}

# One entry
# ---------

def Need(q: Bool, +m: Mm.Buffers, +a: U32) -> Data:
  match q:
    case True{}:
      {Me.Write(m, 1, a, 1) == Some{St.Do(m, 1, a, 1)} : Maybe<&2, Mm.Buffers>}
    case False{}:
      Unit

def Next(q: Bool, +m: Mm.Buffers, +a: U32) -> Mm.Buffers:
  match q:
    case True{}:
      St.Do(m, 1, a, 1)
    case False{}:
      m

def step(q1: Bool, q2: Bool, +t1: Sh.Exp, +t2: Sh.Exp, +at: Sh.Exp, +d: Sh.Code, +ws: Vals(), +m: Mm.Buffers, +x1: U32, +x2: U32, +a: U32, +h1: R.Is(t1, ws, m, x1), +e1: {U32.is_ne(x1, 0) == q1 : Bool}, +h2: R.Is(t2, ws, m, x2), +e2: {U32.is_ne(x2, 0) == q2 : Bool}, +ha: R.Is(at, ws, m, a), n: Need(q1 && q2, m, a)) ->
    {R.Run(G.Seq(G.When(t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End()))), d), 0, 0, ws, m) == R.Run(d, 0, 0, ws, Next(q1 && q2, m, a)) : R.End()}:
  match q1 q2 n:
    case True{} True{} n:
      +u = St.Do(m, 1, a, 1)
      +end = R.Run(d, 0, 0, ws, u)
      R.if.yes(z => {z == end : R.End()}, G.K(1), G.When(t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End()))), Ma.End(), d, 0, 0, ws, m, 1, {==}, {==},
        R.if.yes(z => {R.Then(z, d, 0, 0) == end : R.End()}, t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End())), Ma.End(), Ma.End(), 0, 0, ws, m, x1, h1, e1,
          R.if.yes(z => {R.Then(R.Then(z, Ma.End(), 0, 0), d, 0, 0) == end : R.End()}, t2, Ma.Put(1, at, G.K(1), Ma.End()), Ma.End(), Ma.End(), 0, 0, ws, m, x2, h2, e2,
            R.put(z => {R.Then(R.Then(R.Then(z, Ma.End(), 0, 0), Ma.End(), 0, 0), d, 0, 0) == end : R.End()}, 1, at, G.K(1), Ma.End(), 0, 0, ws, m, a, 1, u, ha, {==}, n, {==}))))
    case True{} False{} _:
      +end = R.Run(d, 0, 0, ws, m)
      R.if.yes(z => {z == end : R.End()}, G.K(1), G.When(t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End()))), Ma.End(), d, 0, 0, ws, m, 1, {==}, {==},
        R.if.yes(z => {R.Then(z, d, 0, 0) == end : R.End()}, t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End())), Ma.End(), Ma.End(), 0, 0, ws, m, x1, h1, e1,
          R.if.no(z => {R.Then(R.Then(z, Ma.End(), 0, 0), d, 0, 0) == end : R.End()}, t2, Ma.Put(1, at, G.K(1), Ma.End()), Ma.End(), Ma.End(), 0, 0, ws, m, x2, h2, e2, {==})))
    case False{} True{} _:
      +end = R.Run(d, 0, 0, ws, m)
      R.if.yes(z => {z == end : R.End()}, G.K(1), G.When(t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End()))), Ma.End(), d, 0, 0, ws, m, 1, {==}, {==},
        R.if.no(z => {R.Then(z, d, 0, 0) == end : R.End()}, t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End())), Ma.End(), Ma.End(), 0, 0, ws, m, x1, h1, e1, {==}))
    case False{} False{} _:
      +end = R.Run(d, 0, 0, ws, m)
      R.if.yes(z => {z == end : R.End()}, G.K(1), G.When(t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End()))), Ma.End(), d, 0, 0, ws, m, 1, {==}, {==},
        R.if.no(z => {R.Then(z, d, 0, 0) == end : R.End()}, t1, G.When(t2, Ma.Put(1, at, G.K(1), Ma.End())), Ma.End(), Ma.End(), 0, 0, ws, m, x1, h1, e1, {==}))

# Its questions
# -------------

def bits(a: Bool, b: Bool) -> {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == (a && b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bits3(a: Bool, b: Bool, c: Bool) -> {U32.is_ne(U32.and(Me.Bit(a), U32.and(Me.Bit(b), Me.Bit(c))), 0) == (a && (b && c)) : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# the word k + 2i of the links
def link(+k: U32, +i: U32, +ws: Vals(), +m: Mm.Buffers, +rl: U32, +x: U32, +hr: {Me.At(U32, ws, G.Rel(), 0) == Some{rl} : Maybe<&2, U32>}, +hs: {Me.Bin.eval(Sh.Bin.shl{}, i, 1) == Some{U32.shln(i, 1n)} : Maybe<&2, U32>}, +hx: {Me.Read(m, 0, U32.add(rl, U32.add(k, U32.shln(i, 1n)))) == Some{x} : Maybe<&2, U32>}) ->
    R.Is(G.M(Ma.Add(G.K(k), Ma.Shl(G.K(i), 1))), ws, m, x):
  +j = U32.add(k, U32.shln(i, 1n))
  R.at(0, Ma.Add(G.V(G.Rel()), Ma.Add(G.K(k), Ma.Shl(G.K(i), 1))), ws, m, U32.add(rl, j), x,
    R.bin(Sh.Bin.add{}, G.V(G.Rel()), Ma.Add(G.K(k), Ma.Shl(G.K(i), 1)), ws, m, rl, j, U32.add(rl, j), hr, R.bin(Sh.Bin.add{}, G.K(k), Ma.Shl(G.K(i), 1), ws, m, k, U32.shln(i, 1n), j, {==}, R.bin(Sh.Bin.shl{}, G.K(i), G.K(1), ws, m, i, 1, U32.shln(i, 1n), {==}, {==}, hs), {==}), {==}), hx)

def X1(+i: U32, +from: U32, +fc: U32) -> U32:
  U32.and(Me.Bit(U32.is_ge(i, from)), Me.Bit(U32.is_lt(i, fc)))

def X2(+i: U32, +r: U32, +p: U32, +ready: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(p, 3)), U32.and(Me.Bit(U32.is_ne(r, 0)), Me.Bit(U32.is_eq(Done(ready, i), 0))))

def one(+r: U32, +p: U32, +i: U32, +d: Sh.Code, +ws: Vals(), +m: Mm.Buffers, +rl: U32, +b: U32, +from: U32, +fc: U32, +ready: U32, h: Reads(ws, rl, b, from, fc, ready),
    +hs: {Me.Bin.eval(Sh.Bin.shl{}, i, 1) == Some{U32.shln(i, 1n)} : Maybe<&2, U32>}, +hd: {Me.Bin.eval(Sh.Bin.shr{}, ready, U32.and(i, 31)) == Some{O.Right(ready, U32.to_nat(U32.and(i, 31)))} : Maybe<&2, U32>},
    +kr: {Me.Read(m, 0, U32.add(rl, U32.add(64, U32.shln(i, 1n)))) == Some{r} : Maybe<&2, U32>}, +kp: {Me.Read(m, 0, U32.add(rl, U32.add(65, U32.shln(i, 1n)))) == Some{p} : Maybe<&2, U32>}, n: Need(Is.dropped(Slot{r, p}, i, from, fc, ready), m, Place(r, b))) ->
      {R.Run(G.Seq(One(i), d), 0, 0, ws, m) == R.Run(d, 0, 0, ws, Next(Is.dropped(Slot{r, p}, i, from, fc, ready), m, Place(r, b))) : R.End()}:
  match h:
    case Tuple{+hr, (+hb, (+ht, (+hf, +hy)))}:
      +q1 = U32.is_ge(i, from) && U32.is_lt(i, fc)
      +q2 = U32.is_ne(p, 3) && (U32.is_ne(r, 0) && U32.is_eq(Done(ready, i), 0))
      +rr = O.Right(ready, U32.to_nat(U32.and(i, 31)))
      +lr = {link(64, i, ws, m, rl, r, hr, hs, kr) : R.Is(G.Entry.rec(G.K(i)), ws, m, r)}
      +lp = {link(65, i, ws, m, rl, p, hr, hs, kp) : R.Is(G.Entry.phase(G.K(i)), ws, m, p)}
      +dn = {R.bin(Sh.Bin.and{}, Ma.Shift(Sh.Bin.shr{}, G.V(G.Ready()), G.K(i)), G.K(1), ws, m, rr, 1, Done(ready, i), R.bin(Sh.Bin.shr{}, G.V(G.Ready()), Ma.And(G.K(i), G.K(31)), ws, m, ready, U32.and(i, 31), rr, hy, {==}, hd), {==}, {==}) : R.Is(G.Entry.done(G.K(i)), ws, m, Done(ready, i))}
      +later = {R.bin(Sh.Bin.add{}, G.K(9), G.Later(), ws, m, 9, U32.xor(b, 1), U32.add(9, U32.xor(b, 1)), {==}, R.bin(Sh.Bin.xor{}, G.V(G.Bank()), G.K(1), ws, m, b, 1, U32.xor(b, 1), hb, {==}, {==}), {==}) : R.Is(Ma.Add(G.K(9), G.Later()), ws, m, U32.add(9, U32.xor(b, 1)))}
      step(q1, q2, T1(i), T2(i), To(i), d, ws, m, X1(i, from, fc), X2(i, r, p, ready), Place(r, b),
        R.bin(Sh.Bin.and{}, Ma.Ge(G.K(i), G.V(G.T2())), Ma.Lt(G.K(i), G.V(G.Fc())), ws, m, Me.Bit(U32.is_ge(i, from)), Me.Bit(U32.is_lt(i, fc)), X1(i, from, fc), R.bin(Sh.Bin.ge{}, G.K(i), G.V(G.T2()), ws, m, i, from, Me.Bit(U32.is_ge(i, from)), {==}, ht, {==}), R.bin(Sh.Bin.lt{}, G.K(i), G.V(G.Fc()), ws, m, i, fc, Me.Bit(U32.is_lt(i, fc)), {==}, hf, {==}), {==}),
        bits(U32.is_ge(i, from), U32.is_lt(i, fc)),
        R.bin(Sh.Bin.and{}, Ma.Ne(G.Entry.phase(G.K(i)), G.K(3)), Ma.And(Ma.Ne(G.Entry.rec(G.K(i)), G.K(0)), Ma.Eq(G.Entry.done(G.K(i)), G.K(0))), ws, m, Me.Bit(U32.is_ne(p, 3)), U32.and(Me.Bit(U32.is_ne(r, 0)), Me.Bit(U32.is_eq(Done(ready, i), 0))), X2(i, r, p, ready), R.bin(Sh.Bin.ne{}, G.Entry.phase(G.K(i)), G.K(3), ws, m, p, 3, Me.Bit(U32.is_ne(p, 3)), lp, {==}, {==}),
          R.bin(Sh.Bin.and{}, Ma.Ne(G.Entry.rec(G.K(i)), G.K(0)), Ma.Eq(G.Entry.done(G.K(i)), G.K(0)), ws, m, Me.Bit(U32.is_ne(r, 0)), Me.Bit(U32.is_eq(Done(ready, i), 0)), U32.and(Me.Bit(U32.is_ne(r, 0)), Me.Bit(U32.is_eq(Done(ready, i), 0))), R.bin(Sh.Bin.ne{}, G.Entry.rec(G.K(i)), G.K(0), ws, m, r, 0, Me.Bit(U32.is_ne(r, 0)), lr, {==}, {==}), R.bin(Sh.Bin.eq{}, G.Entry.done(G.K(i)), G.K(0), ws, m, Done(ready, i), 0, Me.Bit(U32.is_eq(Done(ready, i), 0)), dn, {==}, {==}), {==}), {==}),
        bits3(U32.is_ne(p, 3), U32.is_ne(r, 0), U32.is_eq(Done(ready, i), 0)),
        R.bin(Sh.Bin.add{}, Ma.Shr(G.Entry.rec(G.K(i)), 2), Ma.Add(G.K(9), G.Later()), ws, m, O.Right(r, 2n), U32.add(9, U32.xor(b, 1)), Place(r, b), R.bin(Sh.Bin.shr{}, G.Entry.rec(G.K(i)), G.K(2), ws, m, r, 2, O.Right(r, 2n), lr, {==}, {==}), later, {==}), n)

# All entries
# -----------

# the writes are to the memory, so the links stay
def Outside(cs: St.Stores()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, _, _}, rest}:
      K.P2({U32.is_eq(b, 0) == False{} : Bool}, Outside(rest))

def outside(cs: St.Stores(), +j: U32, h: Outside(cs)) -> {St.Not(cs, 0, j) == True{} : Bool}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+e, more}:
      %Equal.sym(Bool, U32.is_eq(b, 0), False{}, e) : {Bool.and(Bool.not(Bool.and(_, U32.is_eq(i, j))), St.Not(rest, 0, j)) == True{} : Bool}
      outside(rest, j, more)

def stays(+cs: St.Stores(), +v: Mm.Buffers, +j: U32, +x: U32, +t: St.There(cs, v), +o: Outside(cs), h: {Me.Read(v, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(cs, v), 0, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, j), Me.Read(v, 0, j), Some{x}, St.kept(cs, v, 0, j, t, outside(cs, j, o)), h)

def grow.there(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), h: When.in(q, v, Place(r, b))) -> St.There(Grow(q, r, b, cs), v):
  match q h:
    case True{} h:
      (h, t)
    case False{} _:
      t

def grow.out(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +o: Outside(cs)) -> Outside(Grow(q, r, b, cs)):
  match q:
    case True{}:
      ({==}, o)
    case False{}:
      o

def grow.next(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +v: Mm.Buffers) -> {Next(q, St.After(cs, v), Place(r, b)) == St.After(Grow(q, r, b, cs), v) : Mm.Buffers}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def grow.need(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), h: When.in(q, v, Place(r, b))) -> Need(q, St.After(cs, v), Place(r, b)):
  match q h:
    case True{} h:
      St.do.is(St.After(cs, v), 1, Place(r, b), 1, St.after.in(cs, v, 1, Place(r, b), t, h))
    case False{} _:
      Unit{}

# LEMMA: the loop writes these words, and no variable
def loop(es: Slots(), +i: U32, +cs: St.Stores(), +ws: Vals(), +v: Mm.Buffers, +rl: U32, +b: U32, +from: U32, +fc: U32, +ready: U32, +h: Reads(ws, rl, b, from, fc, ready), +t: St.There(cs, v), +o: Outside(cs), sl: Slots.at(es, i, v, rl), ro: Rooms(es, i, b, from, fc, ready, v), sh: Shifts(List.length(&2, Slot, es), i, ready)) ->
    {R.Run(Loop(List.length(&2, Slot, es), i), 0, 0, ws, St.After(cs, v)) == Some{Me.St{ws, St.After(Stores(es, i, b, from, fc, ready, cs), v)}} : R.End()}:
  match es sl ro sh:
    case Nil{} _ _ _:
      {==}
    case Con{Slot{+r, +p}, +rest} Tuple{(kr, kp), sl} Tuple{+hi, ro} Tuple{(hs, hd), sh}:
      +q = Is.dropped(Slot{r, p}, i, from, fc, ready)
      +ds = Grow(q, r, b, cs)
      +n = List.length(&2, Slot, rest)
      +more = Loop(n, U32.inc(i))
      Equal.trans(R.End(), R.Run(G.Seq(One(i), more), 0, 0, ws, St.After(cs, v)), R.Run(more, 0, 0, ws, St.After(ds, v)), Some{Me.St{ws, St.After(Stores(rest, U32.inc(i), b, from, fc, ready, ds), v)}},
        (%grow.next(q, r, b, cs, v) : {R.Run(G.Seq(One(i), more), 0, 0, ws, St.After(cs, v)) == R.Run(more, 0, 0, ws, _) : R.End()};
          one(r, p, i, more, ws, St.After(cs, v), rl, b, from, fc, ready, h, hs, hd, stays(cs, v, U32.add(rl, U32.add(64, U32.shln(i, 1n))), r, t, o, kr), stays(cs, v, U32.add(rl, U32.add(65, U32.shln(i, 1n))), p, t, o, kp), grow.need(q, r, b, cs, v, t, hi))),
        loop(rest, U32.inc(i), ds, ws, v, rl, b, from, fc, ready, h, grow.there(q, r, b, cs, v, t, hi), grow.out(q, r, b, cs, o), sl, ro, sh))

# LEMMA: for the 8 places of the machine
def shifts(+ready: U32) -> Shifts(8n, 0, ready):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))
