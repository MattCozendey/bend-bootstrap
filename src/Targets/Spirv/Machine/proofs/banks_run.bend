import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./places.bend as P
import ./banks_text.bend as T
import ./banks.bend as Bk

# What the lanes read and write of the banks
# ==========================================

def Xs() -> Data:
  List<&2, U32>

def Known(+l: Nat, +two: Nat) -> L.Sets():
  [L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}]

# the word e of the own slice
def Place.of(+e: Sh.Exp) -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e))

def Mine(+l: Nat, +two: Nat, +i: U32) -> U32:
  U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), i))

def mine(+l: Nat, +two: Nat, +i: Nat) -> {Some{Mine(l, two, Gr.U(i))} == Some{P.At(l, two, i)} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Mine(l, two, Gr.U(i)), P.At(l, two, i), P.own(l, two, i))

def slot(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, h: Bt.Slot.is(bs, two, l, i, x)) -> {Me.Read(bs, 0, Mine(l, two, Gr.U(i))) == Some{x} : Maybe<&2, U32>}:
  P.read.at(bs, Mine(l, two, Gr.U(i)), P.At(l, two, i), x, P.own(l, two, i), h)

# A parity turns
# --------------

def Flip(+i: U32) -> Sh.Code:
  Ma.Put(0, Place.of(G.K(i)), Ma.Xor(Sh.Exp.at{0, Place.of(G.K(i))}, G.K(1)), Ma.End())

def flip(+l: Nat, +two: Nat, +i: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +r: L.Room(vs), +kn: L.Has.all(Known(l, two), vs), +h: Bt.Slot.is(bs, two, l, i, x), +w: {Bt.Hold.go(bs, two, l, i, U32.xor(x, 1)) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(Flip(Gr.U(i)), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}:
  +us = Known(l, two)
  %L.selfs(us, vs, kn) : {Me.Code.run(Flip(Gr.U(i)), Gr.U(l), 0, 0, _, bs) == Some{Me.St{_, cs}} : Maybe<&2, Me.St>}
  L.put(0, Place.of(G.K(Gr.U(i))), Ma.Xor(Sh.Exp.at{0, Place.of(G.K(Gr.U(i)))}, G.K(1)), Ma.End(), Gr.U(l), us, vs, bs, P.At(l, two, i), U32.xor(x, 1), cs, r, {==}, mine(l, two, i),
    (%Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, Mine(l, two, Gr.U(i))), Some{x}, slot(bs, l, two, i, x, h)) : {Maybe.bind(&2, U32, U32, _, a => Some{U32.xor(a, 1)}) == Some{U32.xor(x, 1)} : Maybe<&2, U32>}; {==}), w)

def turns() -> T.Turns():
  +vs => +bs => +two => +l => +x => +cs => +r => ba => re => +h => +w => flip(l, two, 48n, vs, bs, cs, x, r, (ba, (re, Unit{})), h, w)

# The classes that are away
# -------------------------

def Aways(k: Nat, +c: Nat) -> Sh.Code:
  match k:
    case 0n:
      Ma.End()
    case 1n+p:
      G.Seq(G.When(Ma.Ge(G.K(Gr.U(T.Pow(c))), G.Width()), Flip(Gr.U(Nat.add(90n, c)))), Aways(p, 1n+c))

def aways.is() -> {Aways(6n, 0n) == G.Group.slice(T.Away()) : Sh.Code}:
  {==}

def ge.is(a: Nat, b: Nat) -> {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      ge.is(a, b)

def pow.small(c: Nat, h: Li.Le(c, 6n)) -> S.Small(T.Pow(c)):
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n+(+p):
      K.ff(S.Small(T.Pow(7n+p)), h)

def one.slot(m: Maybe<&2, U32>, +bs: Mm.Buffers, +two: Nat, +i: Nat, +ds: Mm.Buffers, h: {Maybe.bind(&2, U32, Mm.Buffers, m, x => Bt.Hold.go(bs, two, 0n, i, U32.xor(x, 1))) == Some{ds} : Maybe<&2, Mm.Buffers>}) ->
    Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Bt.Hold.go(bs, two, 0n, i, U32.xor(x, 1)) == Some{ds} : Maybe<&2, Mm.Buffers>}>:
  match m:
    case None{}:
      K.none.some(Mm.Buffers, (Sigma<U32, x => {None{} == Some{x} : Maybe<&2, U32>} & {Bt.Hold.go(bs, two, 0n, i, U32.xor(x, 1)) == Some{ds} : Maybe<&2, Mm.Buffers>}>), ds, h)
    case Some{+x}:
      (x, ({==}, h))

def flip.first(+two: Nat, +i: Nat, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(0n, two), vs),
    s: Sigma<U32, x => {Bt.Slot(bs, two, 0n, i) == Some{x} : Maybe<&2, U32>} & {Bt.Hold.go(bs, two, 0n, i, U32.xor(x, 1)) == Some{ds} : Maybe<&2, Mm.Buffers>}>) -> {Me.Code.run(Flip(Gr.U(i)), 0, 0, 0, vs, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}:
  match s:
    case (+x, (a, b)):
      flip(0n, two, i, vs, bs, ds, x, r, kn, a, b)

def one.if(q: Bool, +c: Sh.Code, +two: Nat, +i: Nat, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(0n, two), vs), +run: {Me.Code.run(c, 0, 0, 0, vs, bs) == L.Branch(q, Flip(Gr.U(i)), Ma.End(), 0, vs, bs) : Maybe<&2, Me.St>},
    h: {T.Count.one(q, bs, two, i) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> {Me.Code.run(c, 0, 0, 0, vs, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, 0, 0, 0, vs, bs), Me.Code.run(Flip(Gr.U(i)), 0, 0, 0, vs, bs), Some{Me.St{vs, ds}}, run, flip.first(two, i, vs, bs, ds, r, kn, one.slot(Bt.Slot(bs, two, 0n, i), bs, two, i, ds, h)))
    case False{}:
      %K.some.inj(Mm.Buffers, bs, ds, h) : {Me.Code.run(c, 0, 0, 0, vs, bs) == Some{Me.St{vs, _}} : Maybe<&2, Me.St>}
      run

def one.class(+c: Nat, +two: Nat, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(0n, two), vs), +hw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +sc: S.Small(T.Pow(c)), +sw: S.Small(w),
    h: {T.Count.one(Nat.is_le(w, T.Pow(c)), bs, two, Nat.add(90n, c)) == Some{ds} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(G.When(Ma.Ge(G.K(Gr.U(T.Pow(c))), G.Width()), Flip(Gr.U(Nat.add(90n, c)))), 0, 0, 0, vs, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}:
  +q = Nat.is_le(w, T.Pow(c))
  +t = Ma.Ge(G.K(Gr.U(T.Pow(c))), G.Width())
  +i = Nat.add(90n, c)
  one.if(q, G.When(t, Flip(Gr.U(i))), two, i, vs, bs, ds, r, kn,
    L.if(t, Flip(Gr.U(i)), Ma.End(), 0, Nil{}, vs, bs, Me.Bit(q), q, r, {==},
      (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Vars(), 0), Some{Gr.U(w)}, hw) : {Maybe.bind(&2, U32, U32, _, b => Some{Me.Bit(U32.is_ge(Gr.U(T.Pow(c)), b))}) == Some{Me.Bit(q)} : Maybe<&2, U32>};
       Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_ge(Gr.U(T.Pow(c)), Gr.U(w)), q, Equal.trans(Bool, U32.is_ge(Gr.U(T.Pow(c)), Gr.U(w)), Nat.is_ge(T.Pow(c), w), q, F.ge.small(T.Pow(c), w, sc, sw), ge.is(T.Pow(c), w)))), L.bit.ne(q)), h)

def step.split(m: Maybe<&2, Mm.Buffers>, +p: Nat, +c: Nat, +two: Nat, +w: Nat, +cs: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, ds => T.Counted(p, c, ds, two, w)) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    Sigma<Mm.Buffers, ds => {m == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Counted(p, c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}>:
  match m:
    case None{}:
      K.none.some(Mm.Buffers, (Sigma<Mm.Buffers, ds => {None{} == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Counted(p, c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}>), cs, h)
    case Some{+ds}:
      (ds, ({==}, h))

def aways.join(+p: Nat, +c: Nat, +two: Nat, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(0n, two), vs), +hw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +sc: S.Small(T.Pow(c)), +sw: S.Small(w),
    s: Sigma<Mm.Buffers, ds => {T.Count.one(Nat.is_le(w, T.Pow(c)), bs, two, Nat.add(90n, c)) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Counted(p, 1n+c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}>,
    next: @+ds: Mm.Buffers -> {T.Counted(p, 1n+c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(Aways(p, 1n+c), 0, 0, 0, vs, ds) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}) ->
    {Me.Code.run(Aways(1n+p, c), 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}:
  match s:
    case (+ds, (a, b)):
      +d = G.When(Ma.Ge(G.K(Gr.U(T.Pow(c))), G.Width()), Flip(Gr.U(Nat.add(90n, c))))
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Aways(1n+p, c), 0, 0, 0, vs, bs), Me.Code.run(Aways(p, 1n+c), 0, 0, 0, vs, ds), Some{Me.St{vs, cs}}, L.seq(d, Aways(p, 1n+c), 0, vs, bs, vs, ds, one.class(c, two, w, vs, bs, ds, r, kn, hw, sc, sw, a)), next(ds)(b))

def aways(k: Nat, +c: Nat, +two: Nat, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(0n, two), vs), +hw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +sw: S.Small(w), +hk: Li.Le(Nat.add(k, c), 6n), h: {T.Counted(k, c, bs, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(Aways(k, c), 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}:
  match k:
    case 0n:
      %K.some.inj(Mm.Buffers, bs, cs, h) : {Some{Me.St{vs, bs}} == Some{Me.St{vs, _}} : Maybe<&2, Me.St>}
      {==}
    case 1n+(+p):
      aways.join(p, c, two, w, vs, bs, cs, r, kn, hw, pow.small(c, K.le.trans(c, Nat.add(1n+p, c), 6n, K.le.right(1n+p, c), hk)), sw, step.split(T.Count.one(Nat.is_le(w, T.Pow(c)), bs, two, Nat.add(90n, c)), p, 1n+c, two, w, cs, h),
        +ds => b => aways(p, 1n+c, two, w, vs, ds, cs, r, kn, hw, sw, (%Equal.sym(Nat, Nat.add(p, 1n+c), 1n+Nat.add(p, c), K.add.succ(p, c)) : Li.Le(_, 6n); hk), b))

def counts() -> T.Counts():
  +vs => +bs => +two => +w => +cs => w6 => +r => hw => ba => re => h => (%aways.is() : {Me.Code.run(_, 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}; aways(6n, 0n, two, w, vs, bs, cs, r, (ba, (re, Unit{})), hw, K.le.trans(w, 64n, 448n, w6, {==}), {==}, h))

# The epoch goes on
# -----------------

def bank.word(b: Bool) -> {U32.add(50, Me.Bit(b)) == Gr.U(Nat.add(50n, A.One(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def says.of(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Con{L.Known{G.T(), Me.Bit(b)}, Known(0n, two)}, vs), +h: Bt.Slot.is(bs, two, 0n, 47n, e),
    +w: {Bt.Hold.go(bs, two, 0n, Nat.add(50n, A.One(b)), e) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(G.Group.slice(G.Hold(Ma.Add(G.K(G.At.epochs()), G.V(G.T())), G.M(G.K(G.At.epoch())), Ma.End())), 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}:
  +us : L.Sets() = Con{L.Known{G.T(), Me.Bit(b)}, Known(0n, two)}
  +at = Place.of(Ma.Add(G.K(G.At.epochs()), G.V(G.T())))
  +ex = {Sh.Exp.at{0, Place.of(G.K(G.At.epoch()))} : Sh.Exp}
  %L.selfs(us, vs, kn) : {Me.Code.run(Ma.Put(0, at, ex, Ma.End()), 0, 0, 0, _, bs) == Some{Me.St{_, cs}} : Maybe<&2, Me.St>}
  L.put(0, at, ex, Ma.End(), 0, us, vs, bs, P.At(0n, two, Nat.add(50n, A.One(b))), e, cs, r, {==},
    (%Equal.sym(U32, U32.add(50, Me.Bit(b)), Gr.U(Nat.add(50n, A.One(b))), bank.word(b)) : {Some{Mine(0n, two, _)} == Some{P.At(0n, two, Nat.add(50n, A.One(b)))} : Maybe<&2, U32>}; mine(0n, two, Nat.add(50n, A.One(b)))), slot(bs, 0n, two, 47n, e, h), w)

def says() -> T.Says():
  +vs => +bs => +two => +b => +e => +cs => +r => ba => re => t => +h => +w => says.of(vs, bs, two, Bool.not(b), e, cs, r, (t, (ba, (re, Unit{}))), h, w)

# The bank of a lane
# ------------------

def less.next(+l: Nat, +p: Nat, h: Li.Le(l, 1n+p), e: {Nat.is_eq(l, 1n+p) == False{} : Bool}) -> Li.Le(l, p):
  K.lt.le(l, 1n+p, K.lt.before(l, 1n+p, K.le.lt(l, 2n+p, h), e))

def Class.is(+l: Nat) -> Bool:
  U32.is_eq(Me.Ones(U32.sub(T.Highest(l), 1)), Gr.U(T.Class(l)))

def Class.all(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      Class.is(1n+p) && Class.all(p)

# what holds of each lane from 1 to k holds of the lane l
def class.pick(b: Bool, +p: Nat, +l: Nat, +e: {Nat.is_eq(l, 1n+p) == b : Bool}, +a: {Class.is(1n+p) && Class.all(p) == True{} : Bool}, h: Li.Le(l, 1n+p), next: {Class.all(p) == True{} : Bool} -> Li.Le(l, p) -> {Class.is(l) == True{} : Bool}) -> {Class.is(l) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, l, 1n+p, K.eq.nat(l, 1n+p, e)) : {Class.is(_) == True{} : Bool}
      K.and.l(Class.is(1n+p), Class.all(p), a)
    case False{}:
      next(K.and.r(Class.is(1n+p), Class.all(p), a))(less.next(l, p, h, e))

def class.in(k: Nat, +l: Nat, +p1: Li.Le(1n, l), a: {Class.all(k) == True{} : Bool}, h: Li.Le(l, k)) -> {Class.is(l) == True{} : Bool}:
  match k:
    case 0n:
      K.ff({Class.is(l) == True{} : Bool}, K.le.trans(1n, l, 0n, p1, h))
    case 1n+(+p):
      class.pick(Nat.is_eq(l, 1n+p), p, l, {==}, a, h, b => g => class.in(p, l, p1, b, g))

def bank.pick(b: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +bk: Bool, +e: {Nat.is_eq(l, 1n+p) == b : Bool}, a: T.Bank.of(bs, two, bk, 1n+p), h: Li.Le(l, 1n+p), next: Li.Le(l, p) -> T.Bank.of(bs, two, bk, l)) -> T.Bank.of(bs, two, bk, l):
  match b:
    case True{}:
      %Equal.sym(Nat, l, 1n+p, K.eq.nat(l, 1n+p, e)) : T.Bank.of(bs, two, bk, _)
      a
    case False{}:
      next(less.next(l, p, h, e))

def bank.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +p1: Li.Le(1n, l), o: T.Banks.of(k, bs, two, b), h: Li.Le(l, k)) -> T.Bank.of(bs, two, b, l):
  match k o:
    case 0n _:
      K.ff(T.Bank.of(bs, two, b, l), K.le.trans(1n, l, 0n, p1, h))
    case 1n+(+p) Tuple{a, +more}:
      bank.pick(Nat.is_eq(l, 1n+p), p, l, bs, two, b, {==}, a, h, g => bank.at(p, l, bs, two, b, p1, more, g))

def Bank.exp() -> Sh.Exp:
  T.X(Ma.Xor(G.V(G.Bank()), G.First(Ma.Add(G.K(G.At.away()), Sh.Exp.ones{Ma.Sub(G.V(Pr.Peer.parent_bit()), G.K(1))}))))

def bank.of(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +x: U32, +p1: Li.Le(1n, l), +h: Li.Le(l, 63n), +r: L.Room(vs), +kn: L.Has.all(Con{L.Known{G.Bank(), x}, Con{L.Known{Pr.Peer.parent_bit(), T.Highest(l)}, Known(l, two)}}, vs), +sx: Bt.Slot.is(bs, two, l, 48n, x), o: T.Bank.of(bs, two, b, l)) ->
    {Me.Exp.eval(Bank.exp(), Gr.U(l), vs, bs) == Some{Me.Bit(b)} : Maybe<&2, U32>}:
  match o:
    case (+z, (+y, (+sz, (+sy, +e)))):
      +us : L.Sets() = Con{L.Known{G.Bank(), x}, Con{L.Known{Pr.Peer.parent_bit(), T.Highest(l)}, Known(l, two)}}
      +base = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
      +c = T.Class(l)
      +i = Nat.add(90n, c)
      +v = Me.Ones(U32.sub(T.Highest(l), 1))
      +q = {No.eq.of(v, Gr.U(c), class.in(63n, l, p1, {==}, h)) : {v == Gr.U(c) : U32}}
      +zx = {K.some.inj(U32, z, x, Equal.trans(Maybe<&2, U32>, Some{z}, Bt.Slot(bs, two, l, 48n), Some{x}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, 48n), Some{z}, sz), sx)) : {z == x : U32}}
      +rd = {(%Equal.sym(U32, v, Gr.U(c), q) : {Me.Read(bs, 0, P.First(base, two, U32.add(90, _))) == Some{y} : Maybe<&2, U32>}; %Gr.nat(90n, c) : {Me.Read(bs, 0, P.First(base, two, _)) == Some{y} : Maybe<&2, U32>};
        P.read.at(bs, P.First(base, two, Gr.U(i)), P.At(0n, two, i), y, P.first(base, two, i), sy)) : {Me.Read(bs, 0, P.First(base, two, U32.add(90, v))) == Some{y} : Maybe<&2, U32>}}
      %L.selfs(us, vs, kn) : {Me.Exp.eval(Bank.exp(), Gr.U(l), _, bs) == Some{Me.Bit(b)} : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Bank.exp(), Gr.U(l), L.Puts(us, vs), bs), L.Ev(Bank.exp(), Gr.U(l), us, vs, bs), Some{Me.Bit(b)}, L.ev(Bank.exp(), Gr.U(l), us, vs, bs, r, {==}),
        (%Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, P.First(base, two, U32.add(90, v))), Some{y}, rd) : {Maybe.bind(&2, U32, U32, _, d => Some{U32.xor(x, d)}) == Some{Me.Bit(b)} : Maybe<&2, U32>};
         %e : {Some{U32.xor(x, y)} == Some{_} : Maybe<&2, U32>}; %zx : {Some{U32.xor(_, y)} == Some{U32.xor(z, y)} : Maybe<&2, U32>}; {==}))

def finds.bank() -> T.Finds.bank():
  +vs => +bs => +two => +l => +b => +x => l0 => +l64 => f => +r => ba => re => pb => +sx => bk =>
    (+p1 = K.lt.le(0n, l, l0);
     +h = K.lt.le(l, 64n, l64);
     bank.of(vs, bs, two, l, b, x, p1, h, r, (bk, (pb, (ba, (re, Unit{})))), sx, bank.at(63n, l, bs, two, b, p1, K.p2.snd(Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(b)), T.Banks.of(63n, bs, two, b), f), h)))
