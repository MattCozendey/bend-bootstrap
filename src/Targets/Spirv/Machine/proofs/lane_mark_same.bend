import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./run.bend as R
import ./slice.bend as Sc
import ./group_turn.bend as Gt
import ./turn_same.bend as Ts
import ./lets.bend as Le
import ./lane_same.bend as La

# What a turn of Rt.scan or Rt.slide in bulk reads of its variables
# ================================================================
#
# As LEMMA turn of ./lane_same.bend, for a mark with the number 1 or 2: of the own variables of the lane such a turn reads On, Rel, Goes and Again, and no other one. So the turn of a lane is the turn of any machine with those four.

def Is.one(ns: List<&2, U32>, +i: U32) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(U32.is_eq(j, i), Is.one(rest, i))

# true at the variables of ns
def Marks(n: Nat, +i: U32, +ns: List<&2, U32>) -> Ts.Mask():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Is.one(ns, i), Marks(p, U32.inc(i), ns)}

def Own() -> Ts.Mask():
  Marks(60n, 28, [G.Rel(), G.Goes(), G.On(), G.Again()])

def Kept() -> Ts.Mask():
  List.append(&2, Bool, Ts.Kept(), Own())

def Seen() -> Ts.Mask():
  List.append(&2, Bool, Ts.Seen(), Own())

def Last() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Ts.No(), Seen()))

# Which code the number of the mark picks
# ---------------------------------------

def Flag() -> Sh.Exp:
  Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(G.On()))

# the operation with X in the place of Bulk
def Go(+X: Sh.Code) -> Sh.Code:
  G.Seq(Ma.Op.code(Ma.Op.go{}), G.When(Flag(), X))

def Pa(+k: U32) -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.PA()), Ma.K(k))

def go.split() -> {La.Go() == Go(G.Bulk()) : Sh.Code}:
  {==}

def end.same(x: R.End(), +k: U32, +i: U32) -> {R.Then(x, Ma.End(), k, i) == x : R.End()}:
  match x:
    case Some{Me.St{ws, u}}:
      {==}
    case None{}:
      {==}

def when.if(x: Maybe<&2, U32>, +a: R.End(), +b: R.End(), +c: R.End(), +k: U32, +i: U32, e: {a == b : R.End()}) -> {Maybe.bind(&2, U32, Me.St, x, y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), a, c), Ma.End(), k, i)) == Maybe.bind(&2, U32, Me.St, x, y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), b, c), Ma.End(), k, i)) : R.End()}:
  %e : {Maybe.bind(&2, U32, Me.St, x, y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), a, c), Ma.End(), k, i)) == Maybe.bind(&2, U32, Me.St, x, y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), _, c), Ma.End(), k, i)) : R.End()}
  {==}

def when.same(+t: Sh.Exp, +A: Sh.Code, +B: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, e: {R.Run(A, k, i, vs, v) == R.Run(B, k, i, vs, v) : R.End()}) -> {R.Run(G.When(t, A), k, i, vs, v) == R.Run(G.When(t, B), k, i, vs, v) : R.End()}:
  when.if(Me.Exp.eval(t, 0, vs, v), R.Run(A, k, i, vs, v), R.Run(B, k, i, vs, v), R.Run(Ma.End(), k, i, vs, v), k, i, e)

# the code of the mark k
def Code(+k: U32) -> Sh.Code:
  Bool.pick(Sh.Code, U32.is_eq(k, 1), G.Slide.bulk(), G.Scan.bulk())

def Two(+k: U32) -> Data:
  Either<&2, &2, {k == 1 : U32}, {k == 2 : U32}>

def pick.one(+vs: Gt.Vars(), +v: Mm.Buffers, +h: La.V(vs, Ma.PA(), 1)) -> {R.Run(G.Bulk(), 61, 61, vs, v) == R.Run(G.Slide.bulk(), 61, 61, vs, v) : R.End()}:
  R.if.yes(q => {q == R.Run(G.Slide.bulk(), 61, 61, vs, v) : R.End()}, Pa(1), G.Slide.bulk(), Sh.Code.if{Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End()}, Ma.End(), 61, 61, vs, v, 1, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(1), vs, v, 1, 1, 1, h, {==}, {==}), {==}, end.same(R.Run(G.Slide.bulk(), 61, 61, vs, v), 61, 61))

def pick.two(+vs: Gt.Vars(), +v: Mm.Buffers, +h: La.V(vs, Ma.PA(), 2)) -> {R.Run(G.Bulk(), 61, 61, vs, v) == R.Run(G.Scan.bulk(), 61, 61, vs, v) : R.End()}:
  +g = R.Run(G.Scan.bulk(), 61, 61, vs, v)
  R.if.no(q => {q == g : R.End()}, Pa(1), G.Slide.bulk(), Sh.Code.if{Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End()}, Ma.End(), 61, 61, vs, v, 0, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(1), vs, v, 2, 1, 0, h, {==}, {==}), {==},
    Equal.trans(R.End(), R.Then(R.Run(Sh.Code.if{Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End()}, 61, 61, vs, v), Ma.End(), 61, 61), R.Run(Sh.Code.if{Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End()}, 61, 61, vs, v), g, end.same(R.Run(Sh.Code.if{Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End()}, 61, 61, vs, v), 61, 61),
      R.if.yes(q => {q == g : R.End()}, Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End(), 61, 61, vs, v, 1, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(2), vs, v, 2, 2, 1, h, {==}, {==}), {==}, end.same(g, 61, 61))))

def pick(+k: U32, +vs: Gt.Vars(), +v: Mm.Buffers, t: Two(k), +h: La.V(vs, Ma.PA(), k)) -> {R.Run(G.Bulk(), 61, 61, vs, v) == R.Run(Code(k), 61, 61, vs, v) : R.End()}:
  match t:
    case Inl{+e}:
      %Equal.sym(U32, k, 1, e) : {R.Run(G.Bulk(), 61, 61, vs, v) == R.Run(Code(_), 61, 61, vs, v) : R.End()}
      pick.one(vs, v, (%e : La.V(vs, Ma.PA(), _); h))
    case Inr{+e}:
      %Equal.sym(U32, k, 2, e) : {R.Run(G.Bulk(), 61, 61, vs, v) == R.Run(Code(_), 61, 61, vs, v) : R.End()}
      pick.two(vs, v, (%e : La.V(vs, Ma.PA(), _); h))

def go.of(r: R.End(), +k: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +t: Two(k), +h: La.V(vs, Ma.PA(), k), +e: {R.Run(Ma.Op.code(Ma.Op.go{}), 61, 61, vs, v) == r : R.End()}) -> {R.Then(r, G.When(Flag(), G.Bulk()), 61, 61) == R.Then(r, G.When(Flag(), Code(k)), 61, 61) : R.End()}:
  match r:
    case None{}:
      {==}
    case Some{Me.St{+ws, +u}}:
      when.same(Flag(), G.Bulk(), Code(k), 61, 61, ws, u, pick(k, ws, u, t, La.stays(Ma.Op.code(Ma.Op.go{}), 61, 61, Ma.PA(), k, vs, v, ws, u, {==}, e, h)))

def seq(+a: Sh.Code, +b: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers) -> {R.Run(G.Seq(a, b), 61, 61, vs, v) == R.Then(R.Run(a, 61, 61, vs, v), b, 61, 61) : R.End()}:
  R.if.yes(q => {q == R.Then(R.Run(a, 61, 61, vs, v), b, 61, 61) : R.End()}, Ma.K(1), a, Ma.End(), b, 61, 61, vs, v, 1, {==}, {==}, {==})

# LEMMA
def go.is(+k: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +t: Two(k), +h: La.V(vs, Ma.PA(), k)) -> {R.Run(La.Go(), 61, 61, vs, v) == R.Run(Go(Code(k)), 61, 61, vs, v) : R.End()}:
  +a = R.Run(Ma.Op.code(Ma.Op.go{}), 61, 61, vs, v)
  Equal.trans(R.End(), R.Run(La.Go(), 61, 61, vs, v), R.Then(a, G.When(Flag(), G.Bulk()), 61, 61), R.Run(Go(Code(k)), 61, 61, vs, v),
    (%Equal.sym(Sh.Code, La.Go(), Go(G.Bulk()), go.split()) : {R.Run(_, 61, 61, vs, v) == R.Then(a, G.When(Flag(), G.Bulk()), 61, 61) : R.End()}; seq(Ma.Op.code(Ma.Op.go{}), G.When(Flag(), G.Bulk()), vs, v)),
    Equal.trans(R.End(), R.Then(a, G.When(Flag(), G.Bulk()), 61, 61), R.Then(a, G.When(Flag(), Code(k)), 61, 61), R.Run(Go(Code(k)), 61, 61, vs, v), go.of(a, k, vs, v, t, h, {==}),
      Equal.sym(R.End(), R.Run(Go(Code(k)), 61, 61, vs, v), R.Then(a, G.When(Flag(), Code(k)), 61, 61), seq(Ma.Op.code(Ma.Op.go{}), G.When(Flag(), Code(k)), vs, v))))

# The number of the mark, after the head
# --------------------------------------

def Rest() -> Sh.Code:
  Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0),
      Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), La.Head.end()))))))))))

def First() -> Sh.Code:
  Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.End()))

def first.split() -> {Ks.Turn.head() == Ks.Seq(First(), Rest()) : Sh.Code}:
  {==}

def head.arg(+vs: Gt.Vars(), +v: Mm.Buffers, +pc: U32, +c: U32, +k: U32, +ws: Gt.Vars(), +u: Mm.Buffers, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +h0: {Me.Read(v, 3, pc) == Some{c} : Maybe<&2, U32>}, +h1: {Me.Read(v, 3, U32.add(pc, 1)) == Some{k} : Maybe<&2, U32>}, run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, ws, u)) -> La.V(ws, Ma.PA(), k):
  +v1 = Me.With(U32, vs, Ma.Code(), 0, c)
  +v2 = Me.With(U32, v1, Ma.PA(), 0, k)
  +hp1 = {Equal.trans(Maybe<&2, U32>, Me.At(U32, v1, Ma.Pc(), 0), Me.At(U32, vs, Ma.Pc(), 0), Some{pc}, Le.with.other(vs, Ma.Code(), Ma.Pc(), 0, c, {==}), hp) : La.V(v1, Ma.Pc(), pc)}
  +one = {R.set(o => {o == Some{Me.St{v2, v}} : R.End()}, Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.End()), 0, 0, vs, v, c, R.at(3, Ma.V(Ma.Pc()), vs, v, pc, c, hp, h0),
    R.set(o => {o == Some{Me.St{v2, v}} : R.End()}, Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.End(), 0, 0, v1, v, k, R.at(3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1)), v1, v, U32.add(pc, 1), k, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(1), v1, v, pc, 1, U32.add(pc, 1), hp1, {==}, {==}), h1), {==})) : {R.Run(First(), 0, 0, vs, v) == Some{Me.St{v2, v}} : R.End()}}
  +sp = {(%Equal.sym(Sh.Code, Ks.Turn.head(), Ks.Seq(First(), Rest()), first.split()) : {R.Run(_, 0, 0, vs, v) == R.Then(R.Run(First(), 0, 0, vs, v), Rest(), 0, 0) : R.End()}; Gt.seq(First(), Rest(), 0, 0, vs, v, {==})) : {R.Run(Ks.Turn.head(), 0, 0, vs, v) == R.Then(R.Run(First(), 0, 0, vs, v), Rest(), 0, 0) : R.End()}}
  La.stays(Rest(), 0, 0, Ma.PA(), k, v2, v, ws, u, {==},
    Equal.trans(R.End(), R.Run(Rest(), 0, 0, v2, v), R.Run(Ks.Turn.head(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Run(Rest(), 0, 0, v2, v), Equal.trans(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Then(R.Run(First(), 0, 0, vs, v), Rest(), 0, 0), R.Run(Rest(), 0, 0, v2, v), sp,
      R.then(o => {o == R.Run(Rest(), 0, 0, v2, v) : R.End()}, R.Run(First(), 0, 0, vs, v), Rest(), 0, 0, v2, v, one, {==}))), run),
    Le.with.same(v1, Ma.PA(), 0, k, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, v1, Ma.PA(), 0), Me.At(U32, vs, Ma.PA(), 0), Le.with.other(vs, Ma.Code(), Ma.PA(), 0, c, {==})) : Ts.Yes(Maybe.is_some(&2, U32, _)); La.fits.some(vs, Ma.PA(), full, {==}))))

# The turn
# --------

def flow.head() -> {Ts.Code.flow(Ks.Turn.head(), Kept()) == Some{Seen()} : Ts.Masks()}:
  {==}

def flow.no() -> {Ts.Code.flow(Ts.No(), Seen()) == Some{Last()} : Ts.Masks()}:
  {==}

def kept.no() -> {Ts.Mask.meet(Kept(), Last()) == Kept() : Ts.Mask()}:
  {==}

def kept(+n: Ts.Mask(), +r: R.End(), +s: Me.St, e: {Ts.Mask.meet(Kept(), n) == Kept() : Ts.Mask()}, h: La.Same(n, r, s)) -> La.Same(Kept(), r, s):
  %e : La.Same(_, r, s)
  La.less(Ts.Mask.meet(Kept(), n), n, r, s, h, vs => Ts.meet.r(vs, Kept(), n), vs => Ts.meet.r(vs, Kept(), n))

def flow.one() -> {Ts.Code.flow(Go(G.Slide.bulk()), Seen()) == Some{Seen()} : Ts.Masks()}:
  {==}

# Rt.scan in bulk
# ---------------
#
# A turn of it finds a place first, and then moves what is there. The flow of ./turn_same.bend does not see that GL and GH are set when T is not 0, so Near says it: the variables
# are the same with GL and GH, or T is 0.

def up.n47(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 47)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 47))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      {==}

def up.n46(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 46)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 46))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n47(r, h)

def up.n45(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 45)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 45))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n46(r, h)

def up.n44(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 44)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 44))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n45(r, h)

def up.n43(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 43)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 43))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n44(r, h)

def up.n42(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 42)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 42))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n43(r, h)

def up.n41(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 41)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 41))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n42(r, h)

def up.n40(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 40)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 40))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n41(r, h)

def up.n39(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 39)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 39))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n40(r, h)

def up.n38(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 38)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 38))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n39(r, h)

def up.n37(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 37)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 37))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n38(r, h)

def up.n36(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 36)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 36))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n37(r, h)

def up.n35(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 35)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 35))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n36(r, h)

def up.n34(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 34)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 34))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n35(r, h)

def up.n33(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 33)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 33))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n34(r, h)

def up.n32(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 32)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 32))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n33(r, h)

def up.n31(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 31)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 31))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n32(r, h)

def up.n30(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 30)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 30))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n31(r, h)

def up.n29(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 29)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 29))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n30(r, h)

def up.n28(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 28)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 28))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n29(r, h)

def up.n27(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 27)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 27))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n28(r, h)

def up.n26(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 26)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 26))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n27(r, h)

def up.n25(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 25)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 25))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n26(r, h)

def up.n24(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 24)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 24))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n25(r, h)

def up.n23(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 23)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 23))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n24(r, h)

def up.n22(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 22)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 22))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n23(r, h)

def up.n21(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 21)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 21))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n22(r, h)

def up.n20(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 20)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 20))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n21(r, h)

def up.n19(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 19)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 19))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n20(r, h)

def up.n18(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 18)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 18))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n19(r, h)

def up.n17(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 17)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 17))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n18(r, h)

def up.n16(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 16)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 16))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n17(r, h)

def up.n15(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 15)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 15))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n16(r, h)

def up.n14(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 14)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 14))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n15(r, h)

def up.n13(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 13)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 13))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n14(r, h)

def up.n12(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 12)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 12))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n13(r, h)

def up.n11(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 11)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 11))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n12(r, h)

def up.n10(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 10)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 10))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n11(r, h)

def up.n9(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 9)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 9))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n10(r, h)

def up.n8(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 8)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 8))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n9(r, h)

def up.n7(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 7)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 7))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n8(r, h)

def up.n6(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 6)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 6))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n7(r, h)

def up.n5(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 5)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 5))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n6(r, h)

def up.n4(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 4)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 4))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n5(r, h)

def up.n3(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 3)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 3))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n4(r, h)

def up.n2(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 2)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 2))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n3(r, h)

def up.n1(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 1)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 1))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n2(r, h)

def up.n0(xs: Gt.Vars(), h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 84, 0)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, xs, 47, 0))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      up.n1(r, h)

def Eq(+m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars()) -> Data:
  {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}

def M0() -> Ts.Mask():
  Ts.Mask.with(Seen(), Ma.Next(), 0, True{})

def M1() -> Ts.Mask():
  Ts.Mask.with(M0(), G.T(), 0, True{})

def N1() -> Ts.Mask():
  Ts.Mask.with(M1(), G.KL(), 0, True{})

def N2() -> Ts.Mask():
  Ts.Mask.with(Ts.Mask.with(N1(), G.GL(), 0, True{}), G.GH(), 0, True{})

def Near(+vs: Gt.Vars(), +us: Gt.Vars()) -> Data:
  Either<&2, &2, Eq(N2(), vs, us), K.P2(Eq(N1(), vs, us), La.V(vs, G.T(), 0))>

def NearSt(+r: R.End(), s: Me.St) -> Data:
  match s:
    case Me.St{+ws, +u}:
      Sigma<&2, &2, Gt.Vars(), xs => K.P2({r == Some{Me.St{xs, u}} : R.End()}, K.P2(Near(ws, xs), K.P2(La.Fits(ws), La.Fits(xs))))>

def near.of(+r: R.End(), s: Me.St, h: La.Same(N2(), r, s)) -> NearSt(r, s):
  match s h:
    case Me.St{+ws, +u} Tuple{+xs, Tuple{+e, Tuple{+q, +f}}}:
      (xs, (e, (Inl{q}, f)))

def seen(+n: Ts.Mask(), +r: R.End(), +s: Me.St, e: {Ts.Mask.meet(Seen(), n) == Seen() : Ts.Mask()}, h: La.Same(n, r, s)) -> La.Same(Seen(), r, s):
  %e : La.Same(_, r, s)
  La.less(Ts.Mask.meet(Seen(), n), n, r, s, h, vs => Ts.meet.r(vs, Seen(), n), vs => Ts.meet.r(vs, Seen(), n))

# Steps that keep Near
def Dq(+c: Sh.Code) -> Type:
  @+vs: Gt.Vars() -> @+us: Gt.Vars() -> @+v: Mm.Buffers -> @+s: Me.St -> @+q: Near(vs, us) -> @+fv: La.Fits(vs) -> @+fu: La.Fits(us) -> @+run: {R.Run(c, 61, 61, vs, v) == Some{s} : R.End()} -> NearSt(R.Run(c, 61, 61, us, v), s)

# Code from Near to the end
def Dr(+c: Sh.Code) -> Type:
  @+vs: Gt.Vars() -> @+us: Gt.Vars() -> @+v: Mm.Buffers -> @+s: Me.St -> @+q: Near(vs, us) -> @+fv: La.Fits(vs) -> @+fu: La.Fits(us) -> @+run: {R.Run(c, 61, 61, vs, v) == Some{s} : R.End()} -> La.Same(Seen(), R.Run(c, 61, 61, us, v), s)

# Code from the same variables of m, with P, to the end
def Do(-P: Gt.Vars() -> Data, +m: Ts.Mask(), +c: Sh.Code) -> Type:
  @+vs: Gt.Vars() -> @+us: Gt.Vars() -> @+v: Mm.Buffers -> @+s: Me.St -> @+q: Eq(m, vs, us) -> @+fv: La.Fits(vs) -> @+fu: La.Fits(us) -> @+p: P(vs) -> @+run: {R.Run(c, 61, 61, vs, v) == Some{s} : R.End()} -> La.Same(Seen(), R.Run(c, 61, 61, us, v), s)

def Find.test() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(G.T()), Ma.K(0)), Ma.Lt(Ma.V(G.KL()), G.Reg(24)))

def Find.body() -> Sh.Code:
  Ma.Let(G.GL(), G.Bulk.at(Ma.V(G.KL())), Ma.Let(G.GH(), G.Bulk.high(Ma.V(G.KL())), Ma.Let(G.T(), G.Bulk.within(G.Reg(20), G.Reg(22)), G.When(Ma.Eq(Ma.V(G.T()), Ma.K(0)), Ma.Let(G.KL(), Ma.Add(Ma.V(G.KL()), Ma.K(8)), Ma.End())))))

def find.split() -> {G.Scan.find() == G.When(Find.test(), Find.body()) : Sh.Code}:
  {==}

def find.flow() -> {Ts.Code.flow(G.Scan.find(), N2()) == Some{N2()} : Ts.Masks()}:
  {==}

def body.flow() -> {Ts.Code.flow(Find.body(), N1()) == Some{N2()} : Ts.Masks()}:
  {==}

def find.two(b: Bool, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: Eq(N1(), vs, us), +z: La.V(vs, G.T(), 0), +fv: La.Fits(vs), +fu: La.Fits(us), +run: {Bool.pick(R.End(), b, R.Run(Find.body(), 61, 61, vs, v), Some{Me.St{vs, v}}) == Some{s} : R.End()}) ->
  NearSt(Bool.pick(R.End(), b, R.Run(Find.body(), 61, 61, us, v), Some{Me.St{us, v}}), s):
  match b:
    case True{}:
      near.of(R.Run(Find.body(), 61, 61, us, v), s, La.same(Find.body(), 61, 61, N1(), N2(), vs, us, v, s, body.flow(), q, fv, fu, run))
    case False{}:
      %K.some.inj(Me.St, Me.St{vs, v}, s, run) : NearSt(Some{Me.St{us, v}}, _)
      (us, ({==}, (Inr{(q, z)}, (fv, fu))))

def when.near(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: Eq(N1(), vs, us), +z: La.V(vs, G.T(), 0), +fv: La.Fits(vs), +fu: La.Fits(us), +run: {R.Run(G.When(Find.test(), Find.body()), 61, 61, vs, v) == Some{s} : R.End()}) -> NearSt(R.Run(G.When(Find.test(), Find.body()), 61, 61, us, v), s):
  X.given(U32, Me.St, NearSt(R.Run(G.When(Find.test(), Find.body()), 61, 61, us, v), s), Me.Exp.eval(Find.test(), 0, vs, v), y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(Find.body(), 61, 61, vs, v), Some{Me.St{vs, v}}), Ma.End(), 61, 61), s, run, y => p => r =>
    (+a = Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(Find.body(), 61, 61, vs, v), Some{Me.St{vs, v}});
      +b = Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(Find.body(), 61, 61, us, v), Some{Me.St{us, v}});
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Find.test(), 0, us, v), Some{y}, Ts.value(Find.test(), N1(), vs, us, v, y, {==}, q, p)) :
        NearSt(Maybe.bind(&2, U32, Me.St, _, y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(Find.body(), 61, 61, us, v), Some{Me.St{us, v}}), Ma.End(), 61, 61)), s);
      %Equal.sym(R.End(), R.Then(b, Ma.End(), 61, 61), b, end.same(b, 61, 61)) : NearSt(_, s);
      find.two(U32.is_ne(y, 0), vs, us, v, s, q, z, fv, fu, Equal.trans(R.End(), a, R.Then(a, Ma.End(), 61, 61), Some{s}, Equal.sym(R.End(), R.Then(a, Ma.End(), 61, 61), a, end.same(a, 61, 61)), r))))

def find.near(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, q: Near(vs, us), +fv: La.Fits(vs), +fu: La.Fits(us), +run: {R.Run(G.Scan.find(), 61, 61, vs, v) == Some{s} : R.End()}) -> NearSt(R.Run(G.Scan.find(), 61, 61, us, v), s):
  match q:
    case Inl{+e}:
      near.of(R.Run(G.Scan.find(), 61, 61, us, v), s, La.same(G.Scan.find(), 61, 61, N2(), N2(), vs, us, v, s, find.flow(), e, fv, fu, run))
    case Inr{Tuple{+e, +z}}:
      %Equal.sym(Sh.Code, G.Scan.find(), G.When(Find.test(), Find.body()), find.split()) : NearSt(R.Run(_, 61, 61, us, v), s)
      when.near(vs, us, v, s, e, z, fv, fu, (%find.split() : {R.Run(_, 61, 61, vs, v) == Some{s} : R.End()}; run))

def find.step() -> Dq(G.Scan.find()):
  +vs => +us => +v => +s => +q => +fv => +fu => +run => find.near(vs, us, v, s, q, fv, fu, run)

def end.step() -> Dq(Ma.End()):
  +vs => +us => +v => +s => +q => +fv => +fu => +run => (%K.some.inj(Me.St, Me.St{vs, v}, s, run) : NearSt(Some{Me.St{us, v}}, _); (us, ({==}, (q, (fv, fu)))))

def unseq(+a: Sh.Code, +b: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, run: {R.Run(G.Seq(a, b), 61, 61, vs, v) == Some{s} : R.End()}) -> {R.Then(R.Run(a, 61, 61, vs, v), b, 61, 61) == Some{s} : R.End()}:
  %seq(a, b, vs, v) : {_ == Some{s} : R.End()}
  run

def seq.near(+b: Sh.Code, +r: R.End(), +ws: Gt.Vars(), +y: Mm.Buffers, +s: Me.St, h: NearSt(r, Me.St{ws, y}), hb: Dq(b), run: {R.Run(b, 61, 61, ws, y) == Some{s} : R.End()}) -> NearSt(R.Then(r, b, 61, 61), s):
  match h:
    case Tuple{+xs, Tuple{+e, Tuple{+q, Tuple{+fw, +fx}}}}:
      R.then(o => NearSt(o, s), r, b, 61, 61, xs, y, e, hb(ws)(xs)(y)(s)(q)(fw)(fx)(run))

def seq.step(+a: Sh.Code, +b: Sh.Code, ha: Dq(a), hb: Dq(b)) -> Dq(G.Seq(a, b)):
  +vs => +us => +v => +s => +q => +fv => +fu => +run =>
    (%Equal.sym(R.End(), R.Run(G.Seq(a, b), 61, 61, us, v), R.Then(R.Run(a, 61, 61, us, v), b, 61, 61), seq(a, b, us, v)) : NearSt(_, s);
      C.ran(NearSt(R.Then(R.Run(a, 61, 61, us, v), b, 61, 61), s), R.Run(a, 61, 61, vs, v), ws => ds => R.Run(b, 61, 61, ws, ds), s, unseq(a, b, vs, v, s, run),
        +ws => +y => +h => +r => seq.near(b, R.Run(a, 61, 61, us, v), ws, y, s, ha(vs)(us)(v)(Me.St{ws, y})(q)(fv)(fu)(h), hb, r)))

def seq.last(+b: Sh.Code, +r: R.End(), +ws: Gt.Vars(), +y: Mm.Buffers, +s: Me.St, h: NearSt(r, Me.St{ws, y}), hb: Dr(b), run: {R.Run(b, 61, 61, ws, y) == Some{s} : R.End()}) -> La.Same(Seen(), R.Then(r, b, 61, 61), s):
  match h:
    case Tuple{+xs, Tuple{+e, Tuple{+q, Tuple{+fw, +fx}}}}:
      R.then(o => La.Same(Seen(), o, s), r, b, 61, 61, xs, y, e, hb(ws)(xs)(y)(s)(q)(fw)(fx)(run))

def seq.end(+a: Sh.Code, +b: Sh.Code, ha: Dq(a), hb: Dr(b)) -> Dr(G.Seq(a, b)):
  +vs => +us => +v => +s => +q => +fv => +fu => +run =>
    (%Equal.sym(R.End(), R.Run(G.Seq(a, b), 61, 61, us, v), R.Then(R.Run(a, 61, 61, us, v), b, 61, 61), seq(a, b, us, v)) : La.Same(Seen(), _, s);
      C.ran(La.Same(Seen(), R.Then(R.Run(a, 61, 61, us, v), b, 61, 61), s), R.Run(a, 61, 61, vs, v), ws => ds => R.Run(b, 61, 61, ws, ds), s, unseq(a, b, vs, v, s, run),
        +ws => +y => +h => +r => seq.last(b, R.Run(a, 61, 61, us, v), ws, y, s, ha(vs)(us)(v)(Me.St{ws, y})(q)(fv)(fu)(h), hb, r)))

# code that is d when T is 0
def zero.near(+c: Sh.Code, +d: Sh.Code, +n2: Ts.Mask(), +n1: Ts.Mask(), +f2: {Ts.Code.flow(c, N2()) == Some{n2} : Ts.Masks()}, +f1: {Ts.Code.flow(d, N1()) == Some{n1} : Ts.Masks()}, +g2: {Ts.Mask.meet(Seen(), n2) == Seen() : Ts.Mask()}, +g1: {Ts.Mask.meet(Seen(), n1) == Seen() : Ts.Mask()},
  +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, q: Near(vs, us), +fv: La.Fits(vs), +fu: La.Fits(us), +run: {R.Run(c, 61, 61, vs, v) == Some{s} : R.End()},
  y1: @+vs: Gt.Vars() -> @+z: La.V(vs, G.T(), 0) -> {R.Run(c, 61, 61, vs, v) == R.Run(d, 61, 61, vs, v) : R.End()}, y2: @+vs: Gt.Vars() -> @+z: La.V(vs, G.T(), 0) -> {R.Run(c, 61, 61, vs, v) == R.Run(d, 61, 61, vs, v) : R.End()}) -> La.Same(Seen(), R.Run(c, 61, 61, us, v), s):
  match q:
    case Inl{+e}:
      seen(n2, R.Run(c, 61, 61, us, v), s, g2, La.same(c, 61, 61, N2(), n2, vs, us, v, s, f2, e, fv, fu, run))
    case Inr{Tuple{+e, +z}}:
      %Equal.sym(R.End(), R.Run(c, 61, 61, us, v), R.Run(d, 61, 61, us, v), y1(us)(Ts.value(Ma.V(G.T()), N1(), vs, us, v, 0, {==}, e, z))) : La.Same(Seen(), _, s)
      seen(n1, R.Run(d, 61, 61, us, v), s, g1, La.same(d, 61, 61, N1(), n1, vs, us, v, s, f1, e, fv, fu, (%y2(vs)(z) : {_ == Some{s} : R.End()}; run)))

def Follows() -> Sh.Code:
  G.Hold(Ma.K(G.At.follow()), Ma.V(G.T()), Ma.End())

def Move() -> Sh.Code:
  G.Seq(G.When(Ma.V(G.T()), G.Scan.move()), Follows())

def Of(+c: Sh.Code, +m: Ts.Mask()) -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(c, m))

def move.zero(+vs: Gt.Vars(), +v: Mm.Buffers, +z: La.V(vs, G.T(), 0)) -> {R.Run(Move(), 61, 61, vs, v) == R.Run(Follows(), 61, 61, vs, v) : R.End()}:
  %Equal.sym(R.End(), R.Run(Move(), 61, 61, vs, v), R.Then(R.Run(G.When(Ma.V(G.T()), G.Scan.move()), 61, 61, vs, v), Follows(), 61, 61), seq(G.When(Ma.V(G.T()), G.Scan.move()), Follows(), vs, v)) : {_ == R.Run(Follows(), 61, 61, vs, v) : R.End()}
  R.then(o => {o == R.Run(Follows(), 61, 61, vs, v) : R.End()}, R.Run(G.When(Ma.V(G.T()), G.Scan.move()), 61, 61, vs, v), Follows(), 61, 61, vs, v, Gt.leave(Ma.V(G.T()), G.Scan.move(), 61, 61, vs, v, 0, z, {==}), {==})

def move.flow() -> {Ts.Code.flow(Move(), N2()) == Some{Of(Move(), N2())} : Ts.Masks()}:
  {==}

def follows.flow() -> {Ts.Code.flow(Follows(), N1()) == Some{Of(Follows(), N1())} : Ts.Masks()}:
  {==}

def move.meet() -> {Ts.Mask.meet(Seen(), Of(Move(), N2())) == Seen() : Ts.Mask()}:
  {==}

def follows.meet() -> {Ts.Mask.meet(Seen(), Of(Follows(), N1())) == Seen() : Ts.Mask()}:
  {==}

def move.end() -> Dr(Move()):
  +vs => +us => +v => +s => +q => +fv => +fu => +run => zero.near(Move(), Follows(), Of(Move(), N2()), Of(Follows(), N1()), move.flow(), follows.flow(), move.meet(), follows.meet(), vs, us, v, s, q, fv, fu, run, +xs => +z => move.zero(xs, v, z), +xs => +z => move.zero(xs, v, z))

def Found() -> Sh.Code:
  Ma.Put(0, G.Bulk.local(0), Ma.Add(Ma.V(G.KL()), Ma.K(8)), G.Seq(G.Scan.move(), Follows()))

def Passed() -> Sh.Code:
  Ma.Put(0, G.Bulk.local(0), Ma.V(G.KL()), G.When(Ma.Ge(Ma.V(G.KL()), G.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End())))

def Take() -> Sh.Code:
  Sh.Code.if{Ma.V(G.T()), Found(), Passed(), Ma.End()}

def take.zero(+vs: Gt.Vars(), +v: Mm.Buffers, +z: La.V(vs, G.T(), 0)) -> {R.Run(Take(), 61, 61, vs, v) == R.Run(Passed(), 61, 61, vs, v) : R.End()}:
  R.if.no(o => {o == R.Run(Passed(), 61, 61, vs, v) : R.End()}, Ma.V(G.T()), Found(), Passed(), Ma.End(), 61, 61, vs, v, 0, z, {==}, end.same(R.Run(Passed(), 61, 61, vs, v), 61, 61))

def take.flow() -> {Ts.Code.flow(Take(), N2()) == Some{Of(Take(), N2())} : Ts.Masks()}:
  {==}

def passed.flow() -> {Ts.Code.flow(Passed(), N1()) == Some{Of(Passed(), N1())} : Ts.Masks()}:
  {==}

def take.meet() -> {Ts.Mask.meet(Seen(), Of(Take(), N2())) == Seen() : Ts.Mask()}:
  {==}

def passed.meet() -> {Ts.Mask.meet(Seen(), Of(Passed(), N1())) == Seen() : Ts.Mask()}:
  {==}

def take.end() -> Dr(Take()):
  +vs => +us => +v => +s => +q => +fv => +fu => +run => zero.near(Take(), Passed(), Of(Take(), N2()), Of(Passed(), N1()), take.flow(), passed.flow(), take.meet(), passed.meet(), vs, us, v, s, q, fv, fu, run, +xs => +z => take.zero(xs, v, z), +xs => +z => take.zero(xs, v, z))

# The first part
def do.set(-P: Gt.Vars() -> Data, -Q: Gt.Vars() -> Data, +w: U32, +e: Sh.Exp, +d: Sh.Code, +m: Ts.Mask(), +ok: Ts.Yes(Ts.Exp.reads(e, m)), k: @+vs: Gt.Vars() -> @+v: Mm.Buffers -> @+x: U32 -> @+f: R.Is(e, vs, v, x) -> @+p: P(vs) -> Q(Me.With(U32, vs, w, 0, x)), h: Do(Q, Ts.Mask.with(m, w, 0, True{}), d)) -> Do(P, m, Sh.Code.set{w, e, d}):
  +vs => +us => +v => +s => +q => +fv => +fu => +p => +run =>
    (+m1 = Ts.Mask.with(m, w, 0, True{});
      X.given(U32, Me.St, La.Same(Seen(), R.Run(Sh.Code.set{w, e, d}, 61, 61, us, v), s), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, 61, 61, Me.With(U32, vs, w, 0, x), v), s, run, +x => +y => +r =>
        R.set(o => La.Same(Seen(), o, s), w, e, d, 61, 61, us, v, x, Ts.value(e, m, vs, us, v, x, ok, q, y),
          h(Me.With(U32, vs, w, 0, x))(Me.With(U32, us, w, 0, x))(v)(s)(K.trans3(Gt.Vars(), Ts.Only(Me.With(U32, vs, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.Only(Me.With(U32, us, w, 0, x), m1),
            Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Gt.Vars(), Gt.Vars(), z => Ts.Only(Me.With(U32, z, w, 0, x), m1), Ts.Only(vs, m), Ts.Only(us, m), q),
            Equal.sym(Gt.Vars(), Ts.Only(Me.With(U32, us, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.with(us, m, w, 0, True{}, x))))(La.full.with(vs, w, x, fv))(La.full.with(us, w, x, fu))(k(vs)(v)(x)(y)(p))(r))))

def pick.end(b: Bool, +x: R.End(), +y: R.End(), +x2: R.End(), +y2: R.End(), +s: Me.St, h: {Bool.pick(R.End(), b, x, y) == Some{s} : R.End()}, f: @+h: {x == Some{s} : R.End()} -> La.Same(Seen(), x2, s), g: @+h: {y == Some{s} : R.End()} -> La.Same(Seen(), y2, s)) -> La.Same(Seen(), Bool.pick(R.End(), b, x2, y2), s):
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def do.if(-P: Gt.Vars() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +m: Ts.Mask(), +ok: Ts.Yes(Ts.Exp.reads(t, m)), ha: Do(P, m, a), hb: Do(P, m, b)) -> Do(P, m, Sh.Code.if{t, a, b, Ma.End()}):
  +vs => +us => +v => +s => +q => +fv => +fu => +p => +run =>
    X.given(U32, Me.St, La.Same(Seen(), R.Run(Sh.Code.if{t, a, b, Ma.End()}, 61, 61, us, v), s), Me.Exp.eval(t, 0, vs, v), y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(a, 61, 61, vs, v), R.Run(b, 61, 61, vs, v)), Ma.End(), 61, 61), s, run, +y => +z => +r =>
      (+x1 = Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(a, 61, 61, vs, v), R.Run(b, 61, 61, vs, v));
        +x2 = Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(a, 61, 61, us, v), R.Run(b, 61, 61, us, v));
        %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, us, v), Some{y}, Ts.value(t, m, vs, us, v, y, ok, q, z)) :
          La.Same(Seen(), Maybe.bind(&2, U32, Me.St, _, y => R.Then(Bool.pick(R.End(), U32.is_ne(y, 0), R.Run(a, 61, 61, us, v), R.Run(b, 61, 61, us, v)), Ma.End(), 61, 61)), s);
        %Equal.sym(R.End(), R.Then(x2, Ma.End(), 61, 61), x2, end.same(x2, 61, 61)) : La.Same(Seen(), _, s);
        pick.end(U32.is_ne(y, 0), R.Run(a, 61, 61, vs, v), R.Run(b, 61, 61, vs, v), R.Run(a, 61, 61, us, v), R.Run(b, 61, 61, us, v), s,
          Equal.trans(R.End(), x1, R.Then(x1, Ma.End(), 61, 61), Some{s}, Equal.sym(R.End(), R.Then(x1, Ma.End(), 61, 61), x1, end.same(x1, 61, 61)), r),
          h => ha(vs)(us)(v)(s)(q)(fv)(fu)(p)(h), h => hb(vs)(us)(v)(s)(q)(fv)(fu)(p)(h))))

def do.flow(-P: Gt.Vars() -> Data, +c: Sh.Code, +m: Ts.Mask(), +n: Ts.Mask(), +f: {Ts.Code.flow(c, m) == Some{n} : Ts.Masks()}, +e: {Ts.Mask.meet(Seen(), n) == Seen() : Ts.Mask()}) -> Do(P, m, c):
  +vs => +us => +v => +s => +q => +fv => +fu => +p => +run => seen(n, R.Run(c, 61, 61, us, v), s, e, La.same(c, 61, 61, m, n, vs, us, v, s, f, q, fv, fu, run))

def Zero(+vs: Gt.Vars()) -> Data:
  La.V(vs, G.T(), 0)

def Long(+vs: Gt.Vars()) -> Data:
  La.V(vs, G.Again(), 0)

def do.near(+c: Sh.Code, h: Dr(c)) -> Do(vs => Zero(vs), N1(), c):
  +vs => +us => +v => +s => +q => +fv => +fu => +p => +run => h(vs)(us)(v)(s)(Inr{(q, p)})(fv)(fu)(run)

def Finds() -> Sh.Code:
  G.Each(~(_ => G.Scan.find()), 4n, 0)

def finds.step() -> Dq(Finds()):
  seq.step(G.Scan.find(), G.Each(~(_ => G.Scan.find()), 3n, 1), find.step(), seq.step(G.Scan.find(), G.Each(~(_ => G.Scan.find()), 2n, 2), find.step(), seq.step(G.Scan.find(), G.Each(~(_ => G.Scan.find()), 1n, 3), find.step(), seq.step(G.Scan.find(), Ma.End(), find.step(), end.step()))))

def Again.one() -> Sh.Code:
  Ma.Let(G.KL(), Ma.Sub(G.Reg(24), Ma.K(8)), G.Seq(G.Scan.find(), Move()))

def Again.two() -> Sh.Code:
  Ma.Let(G.KL(), Sh.Exp.at{0, G.Bulk.local(0)}, G.Seq(Finds(), Take()))

def Rest.no() -> Sh.Code:
  Ma.Let(G.T(), Ma.K(0), Sh.Code.if{G.M(Ma.K(G.At.follow())), Again.one(), Again.two(), Ma.End()})

def scan.split() -> {G.Scan.bulk() == Ma.Let(Ma.Next(), Ma.V(Ma.Pc()), Sh.Code.if{G.M(Ma.K(G.At.copy())), G.Scan.rest(), Rest.no(), Ma.End()}) : Sh.Code}:
  {==}

def rest.flow() -> {Ts.Code.flow(G.Scan.rest(), M0()) == Some{Of(G.Scan.rest(), M0())} : Ts.Masks()}:
  {==}

def rest.meet() -> {Ts.Mask.meet(Seen(), Of(G.Scan.rest(), M0())) == Seen() : Ts.Mask()}:
  {==}

def long.some(+vs: Gt.Vars(), h: Long(vs)) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, G.Again(), 0))):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Again(), 0), Some{0}, h) : Ts.Yes(Maybe.is_some(&2, U32, _))
  {==}

def zero.set(+vs: Gt.Vars(), +v: Mm.Buffers, +x: U32, f: R.Is(Ma.K(0), vs, v, x), +p: Long(vs)) -> Zero(Me.With(U32, vs, G.T(), 0, x)):
  %K.some.inj(U32, 0, x, f) : Zero(Me.With(U32, vs, G.T(), 0, _))
  Le.with.same(vs, G.T(), 0, 0, up.n0(vs, long.some(vs, p)))

def keep.other(+vs: Gt.Vars(), +w: U32, +i: U32, +x: U32, +ne: {U32.is_eq(w, i) == False{} : Bool}, +p: La.V(vs, i, 0)) -> La.V(Me.With(U32, vs, w, 0, x), i, 0):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, w, 0, x), i, 0), Me.At(U32, vs, i, 0), Some{0}, Le.with.other(vs, w, i, 0, x, ne), p)

def scan.do() -> Do(vs => Long(vs), Seen(), G.Scan.bulk()):
  %Equal.sym(Sh.Code, G.Scan.bulk(), Ma.Let(Ma.Next(), Ma.V(Ma.Pc()), Sh.Code.if{G.M(Ma.K(G.At.copy())), G.Scan.rest(), Rest.no(), Ma.End()}), scan.split()) : Do(vs => Long(vs), Seen(), _)
  do.set(vs => Long(vs), vs => Long(vs), Ma.Next(), Ma.V(Ma.Pc()), Sh.Code.if{G.M(Ma.K(G.At.copy())), G.Scan.rest(), Rest.no(), Ma.End()}, Seen(), {==}, +vs => +v => +x => +f => +p => keep.other(vs, Ma.Next(), G.Again(), x, {==}, p),
    do.if(vs => Long(vs), G.M(Ma.K(G.At.copy())), G.Scan.rest(), Rest.no(), M0(), {==}, do.flow(vs => Long(vs), G.Scan.rest(), M0(), Of(G.Scan.rest(), M0()), rest.flow(), rest.meet()),
      do.set(vs => Long(vs), vs => Zero(vs), G.T(), Ma.K(0), Sh.Code.if{G.M(Ma.K(G.At.follow())), Again.one(), Again.two(), Ma.End()}, M0(), {==}, +vs => +v => +x => +f => +p => zero.set(vs, v, x, f, p),
        do.if(vs => Zero(vs), G.M(Ma.K(G.At.follow())), Again.one(), Again.two(), M1(), {==},
          do.set(vs => Zero(vs), vs => Zero(vs), G.KL(), Ma.Sub(G.Reg(24), Ma.K(8)), G.Seq(G.Scan.find(), Move()), M1(), {==}, +vs => +v => +x => +f => +p => keep.other(vs, G.KL(), G.T(), x, {==}, p), do.near(G.Seq(G.Scan.find(), Move()), seq.end(G.Scan.find(), Move(), find.step(), move.end()))),
          do.set(vs => Zero(vs), vs => Zero(vs), G.KL(), Sh.Exp.at{0, G.Bulk.local(0)}, G.Seq(Finds(), Take()), M1(), {==}, +vs => +v => +x => +f => +p => keep.other(vs, G.KL(), G.T(), x, {==}, p), do.near(G.Seq(Finds(), Take()), seq.end(Finds(), Take(), finds.step(), take.end())))))))

def end.do() -> Do(vs => Long(vs), Seen(), Ma.End()):
  do.flow(vs => Long(vs), Ma.End(), Seen(), Seen(), {==}, {==})

def op.flow() -> {Ts.Code.flow(Ma.Op.code(Ma.Op.go{}), Seen()) == Some{Of(Ma.Op.code(Ma.Op.go{}), Seen())} : Ts.Masks()}:
  {==}

def op.meet() -> {Ts.Mask.meet(Seen(), Of(Ma.Op.code(Ma.Op.go{}), Seen())) == Seen() : Ts.Mask()}:
  {==}

def scan.go(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: Eq(Seen(), vs, us), +fv: La.Fits(vs), +fu: La.Fits(us), +p: Long(vs), +run: {R.Run(Go(G.Scan.bulk()), 61, 61, vs, v) == Some{s} : R.End()}) -> La.Same(Seen(), R.Run(Go(G.Scan.bulk()), 61, 61, us, v), s):
  +a = {Ma.Op.code(Ma.Op.go{}) : Sh.Code}
  +b = G.When(Flag(), G.Scan.bulk())
  %Equal.sym(R.End(), R.Run(Go(G.Scan.bulk()), 61, 61, us, v), R.Then(R.Run(a, 61, 61, us, v), b, 61, 61), seq(a, b, us, v)) : La.Same(Seen(), _, s)
  C.ran(La.Same(Seen(), R.Then(R.Run(a, 61, 61, us, v), b, 61, 61), s), R.Run(a, 61, 61, vs, v), ws => ds => R.Run(b, 61, 61, ws, ds), s, unseq(a, b, vs, v, s, run),
    +ws => +y => +h => +r => La.then(Seen(), Seen(), b, 61, 61, R.Run(a, 61, 61, us, v), ws, y, s, seen(Of(a, Seen()), R.Run(a, 61, 61, us, v), Me.St{ws, y}, op.meet(), La.same(a, 61, 61, Seen(), Of(a, Seen()), vs, us, v, Me.St{ws, y}, op.flow(), q, fv, fu, h)),
      +zs => +q2 => +fx => +fz => do.if(vs => Long(vs), Flag(), G.Scan.bulk(), Ma.End(), Seen(), {==}, scan.do(), end.do())(ws)(zs)(y)(s)(q2)(fx)(fz)(La.stays(a, 61, 61, G.Again(), 0, vs, v, ws, y, {==}, h, p))(r)))

def go.same(+k: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, t: Two(k), +q: Eq(Seen(), vs, us), +fv: La.Fits(vs), +fu: La.Fits(us), +p: Long(vs), +run: {R.Run(Go(Code(k)), 61, 61, vs, v) == Some{s} : R.End()}) -> La.Same(Seen(), R.Run(Go(Code(k)), 61, 61, us, v), s):
  match t:
    case Inl{+e}:
      %Equal.sym(U32, k, 1, e) : La.Same(Seen(), R.Run(Go(Code(_)), 61, 61, us, v), s)
      La.same(Go(G.Slide.bulk()), 61, 61, Seen(), Seen(), vs, us, v, s, flow.one(), q, fv, fu, (%e : {R.Run(Go(Code(_)), 61, 61, vs, v) == Some{s} : R.End()}; run))
    case Inr{+e}:
      %Equal.sym(U32, k, 2, e) : La.Same(Seen(), R.Run(Go(Code(_)), 61, 61, us, v), s)
      scan.go(vs, us, v, s, q, fv, fu, p, (%e : {R.Run(Go(Code(_)), 61, 61, vs, v) == Some{s} : R.End()}; run))

def last(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Seen()) == Ts.Only(us, Seen()) : Gt.Vars()}, +fv: La.Fits(vs), +fu: La.Fits(us), +c: La.V(vs, Ma.Code(), 189), +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0),
  run: {R.Run(Gt.Group.tail(), 0, 0, vs, v) == Some{s} : R.End()}) -> La.Same(Kept(), R.Run(Gt.Group.tail(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, us, v), R.Run(Ts.No(), 0, 0, us, v), La.tail.is(us, v, Ts.value(Ma.V(Ma.Code()), Seen(), vs, us, v, 189, {==}, q, c), Ts.value(Ma.V(G.Goes()), Seen(), vs, us, v, 0, {==}, q, g), Ts.value(Ma.V(G.Again()), Seen(), vs, us, v, 0, {==}, q, a))) : La.Same(Kept(), _, s)
  kept(Last(), R.Run(Ts.No(), 0, 0, us, v), s, kept.no(), La.same(Ts.No(), 0, 0, Seen(), Last(), vs, us, v, s, flow.no(), q, fv, fu,
    Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, vs, v), R.Run(Gt.Group.tail(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, vs, v), R.Run(Ts.No(), 0, 0, vs, v), La.tail.is(vs, v, c, g, a)), run)))

def sw.is(+k: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +t: Two(k), +pv: La.V(vs, Ma.PA(), k), +c: La.V(vs, Ma.Code(), 189)) -> {R.Run(Gt.Group.sw(), 0, 0, vs, v) == R.Then(R.Run(Go(Code(k)), 61, 61, vs, v), Gt.Group.tail(), 0, 0) : R.End()}:
  R.switch(o => {o == R.Then(R.Run(Go(Code(k)), 61, 61, vs, v), Gt.Group.tail(), 0, 0) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), 0, 0, vs, v, 61, La.number(vs, v, c),
    Equal.cong(R.End(), R.End(), o => R.Then(o, Gt.Group.tail(), 0, 0), R.Run(G.Group.cases(Ma.Ops.all()), 61, 0, vs, v), R.Run(Go(Code(k)), 61, 61, vs, v), Equal.trans(R.End(), R.Run(G.Group.cases(Ma.Ops.all()), 61, 0, vs, v), R.Run(La.Go(), 61, 61, vs, v), R.Run(Go(Code(k)), 61, 61, vs, v), La.go.is(vs, v), go.is(k, vs, v, t, pv))))

def go.keeps(+k: U32, +w: U32, t: Two(k), h: Ts.Yes(Ts.Code.keeps(Go(G.Slide.bulk()), w) && Ts.Code.keeps(Go(G.Scan.bulk()), w))) -> Ts.Yes(Ts.Code.keeps(Go(Code(k)), w)):
  match t:
    case Inl{+e}:
      %Equal.sym(U32, k, 1, e) : Ts.Yes(Ts.Code.keeps(Go(Code(_)), w))
      K.and.l(Ts.Code.keeps(Go(G.Slide.bulk()), w), Ts.Code.keeps(Go(G.Scan.bulk()), w), h)
    case Inr{+e}:
      %Equal.sym(U32, k, 2, e) : Ts.Yes(Ts.Code.keeps(Go(Code(_)), w))
      K.and.r(Ts.Code.keeps(Go(G.Slide.bulk()), w), Ts.Code.keeps(Go(G.Scan.bulk()), w), h)

def go.stays(+k: U32, +w: U32, +x: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +t: Two(k), +ok: Ts.Yes(Ts.Code.keeps(Go(G.Slide.bulk()), w) && Ts.Code.keeps(Go(G.Scan.bulk()), w)), run: Gt.Runs(Go(Code(k)), 61, 61, vs, v, ws, u), h: La.V(vs, w, x)) -> La.V(ws, w, x):
  La.stays(Go(Code(k)), 61, 61, w, x, vs, v, ws, u, go.keeps(k, w, t, ok), run, h)

def op(+k: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Seen()) == Ts.Only(us, Seen()) : Gt.Vars()}, +fv: La.Fits(vs), +fu: La.Fits(us), +c: La.V(vs, Ma.Code(), 189), +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0),
  +t: Two(k), +pv: La.V(vs, Ma.PA(), k), run: {R.Run(Gt.Group.sw(), 0, 0, vs, v) == Some{s} : R.End()}) -> La.Same(Kept(), R.Run(Gt.Group.sw(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, us, v), R.Then(R.Run(Go(Code(k)), 61, 61, us, v), Gt.Group.tail(), 0, 0), sw.is(k, us, v, t, Ts.value(Ma.V(Ma.PA()), Seen(), vs, us, v, k, {==}, q, pv), Ts.value(Ma.V(Ma.Code()), Seen(), vs, us, v, 189, {==}, q, c))) : La.Same(Kept(), _, s)
  C.ran(La.Same(Kept(), R.Then(R.Run(Go(Code(k)), 61, 61, us, v), Gt.Group.tail(), 0, 0), s), R.Run(Go(Code(k)), 61, 61, vs, v), ws => ds => R.Run(Gt.Group.tail(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Go(Code(k)), 61, 61, vs, v), Gt.Group.tail(), 0, 0), R.Run(Gt.Group.sw(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, vs, v), R.Then(R.Run(Go(Code(k)), 61, 61, vs, v), Gt.Group.tail(), 0, 0), sw.is(k, vs, v, t, pv, c)), run),
    +xs => +y => +h => +r => La.then(Seen(), Kept(), Gt.Group.tail(), 0, 0, R.Run(Go(Code(k)), 61, 61, us, v), xs, y, s, go.same(k, vs, us, v, Me.St{xs, y}, t, q, fv, fu, a, h), +zs => +q2 => +fx => +fz =>
      last(xs, zs, y, s, q2, fx, fz, go.stays(k, Ma.Code(), 189, vs, v, xs, y, t, {==}, h, c), go.stays(k, G.Goes(), 0, vs, v, xs, y, t, {==}, h, g), go.stays(k, G.Again(), 0, vs, v, xs, y, t, {==}, h, a), r)))

# LEMMA: a turn at the mark k. From other variables, with the same registers and the same four own ones, it ends with the same buffers and the same values in them
def turn(+k: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +pc: U32, +q: {Ts.Only(vs, Kept()) == Ts.Only(us, Kept()) : Gt.Vars()}, +fv: La.Fits(vs), +fu: La.Fits(us), +hp: La.V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, +t: Two(k), +ck: {Me.Read(v, 3, U32.add(pc, 1)) == Some{k} : Maybe<&2, U32>}, +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0),
  run: {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> La.Same(Kept(), R.Run(G.Group.turn(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, us, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Gt.Group.sw(), 0, 0), La.turn.is(us, v)) : La.Same(Kept(), _, s)
  C.ran(La.Same(Kept(), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Gt.Group.sw(), 0, 0), s), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Gt.Group.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), La.turn.is(vs, v)), run),
    +xs => +y => +h => +r => La.then(Seen(), Kept(), Gt.Group.sw(), 0, 0, R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, s, La.same(Ks.Turn.head(), 0, 0, Kept(), Seen(), vs, us, v, Me.St{xs, y}, flow.head(), q, fv, fu, h), +zs => +q2 => +fx => +fz =>
      op(k, xs, zs, y, s, q2, fx, fz, La.head.code(vs, v, pc, xs, y, fv, hp, c, h), La.stays(Ks.Turn.head(), 0, 0, G.Goes(), 0, vs, v, xs, y, {==}, h, g), La.stays(Ks.Turn.head(), 0, 0, G.Again(), 0, vs, v, xs, y, {==}, h, a), t, head.arg(vs, v, pc, 189, k, xs, y, fv, hp, c, ck, h), r)))
