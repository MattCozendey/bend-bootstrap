import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./words.bend as Wo
import ./places.bend as P
import ./banks_text.bend as Bn
import ./width_text.bend as T

# The greatest power of two
# =========================

def Xs() -> Data:
  List<&2, U32>

# a word is less than 2 to its length
def below.bit(k: Nat, b: Bool, +t: Nat, h: Li.Le(1n+t, Bi.Pow(k))) -> Li.Le(1n+No.bit(b, t), Bi.Pow(Bi.Len.if(k, b))):
  match k b:
    case 0n False{}:
      %Equal.sym(Nat, t, 0n, K.le.zero(t, h)) : Li.Le(1n+Nat.double(_), 1n)
      {==}
    case 0n True{}:
      %Equal.sym(Nat, t, 0n, K.le.zero(t, h)) : Li.Le(2n+Nat.double(_), 2n)
      {==}
    case 1n+(+p) False{}:
      K.le.trans(1n+Nat.double(t), 2n+Nat.double(t), Nat.double(Bi.Pow(1n+p)), K.le.succ(Nat.double(t), Nat.double(t), K.le.refl(Nat.double(t))), K.double.le(1n+t, Bi.Pow(1n+p), h))
    case 1n+(+p) True{}:
      K.double.le(1n+t, Bi.Pow(1n+p), h)

def below(n: Nat, w: Word(n)) -> Li.Le(1n+Word.to_nat(n, w), Bi.Pow(Bi.Len(n, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      below.bit(Bi.Len(p, t), False{}, Word.to_nat(p, t), below(p, t))
    case 1n+(+p) WCon{True{}, +t}:
      below.bit(Bi.Len(p, t), True{}, Word.to_nat(p, t), below(p, t))

def below.word(x: U32) -> Li.Le(1n+U32.to_nat(x), Bi.Pow(Bi.Le32(x))):
  match x:
    case U32{w}:
      below(Nu.n32(), w)

def one.pow(k: Nat) -> Li.Le(1n, Nat.pow(2n, k)):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([Nat.pow(2n, p)], [Li.Hy{1n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.k{1n}, Li.Ex.mul{2n, Li.Ex.v{0n}}, {==}, (one.pow(p), {==}))

def six(+p: Nat) -> Li.Le(64n, Nat.pow(2n, 6n+p)):
  Li.lin([Nat.pow(2n, p)], [Li.Hy{64n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.k{64n}, Li.Ex.mul{2n, Li.Ex.mul{2n, Li.Ex.mul{2n, Li.Ex.mul{2n, Li.Ex.mul{2n, Li.Ex.mul{2n, Li.Ex.v{0n}}}}}}}, {==}, (one.pow(p), {==}))

def min.of(a: Nat, b: Nat, h: Li.Le(a, b)) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({0n == 1n+p : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(p, q), p, min.of(p, q, h))

# 2 to one less than the length, for a length of at least 7
def big(k: Nat, h: Li.Le(65n, Bi.Pow(k))) -> {Nat.min(64n, Nat.pow(2n, Bi.pred(k))) == 64n : Nat}:
  match k:
    case 0n:
      K.ff({Nat.min(64n, 1n) == 64n : Nat}, h)
    case 1n:
      K.ff({Nat.min(64n, 1n) == 64n : Nat}, h)
    case 2n:
      K.ff({Nat.min(64n, 2n) == 64n : Nat}, h)
    case 3n:
      K.ff({Nat.min(64n, 4n) == 64n : Nat}, h)
    case 4n:
      K.ff({Nat.min(64n, 8n) == 64n : Nat}, h)
    case 5n:
      K.ff({Nat.min(64n, 16n) == 64n : Nat}, h)
    case 6n:
      K.ff({Nat.min(64n, 32n) == 64n : Nat}, h)
    case 7n+(+p):
      min.of(64n, Nat.pow(2n, 6n+p), six(p))

def wide.big(+n: Nat, +f: {N.fits(Nu.n32(), n) == True{} : Bool}, h: Li.Le(64n, n)) -> {T.Wide(n) == 64n : Nat}:
  +x = Gr.U(n)
  %Equal.sym(Nat, U32.log2(x), Bi.pred(Bi.Le32(x)), Bi.log2.is(x)) : {Nat.min(64n, Nat.pow(2n, _)) == 64n : Nat}
  big(Bi.Le32(x), K.le.trans(65n, 1n+n, Bi.Pow(Bi.Le32(x)), h, (%N.fits.eq(Nu.n32(), n, f) : Li.Le(1n+_, Bi.Pow(Bi.Le32(x))); below.word(x))))

# as the shader finds it
def Up(+x: U32, +n: Nat) -> U32:
  U32.or(x, O.Right(x, n))

def Floor(+x: U32) -> U32:
  O.Right(U32.add(Up(Up(Up(x, 1n), 2n), 4n), 1), 1n)

def Floors(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      U32.is_eq(Floor(Gr.U(1n+p)), Gr.U(T.Wide(1n+p))) && Floors(p)

def floor.if(b: Bool, +p: Nat, +n: Nat, +e: {Nat.is_eq(n, 1n+p) == b : Bool}, +a: {U32.is_eq(Floor(Gr.U(1n+p)), Gr.U(T.Wide(1n+p))) && Floors(p) == True{} : Bool}, h: Li.Le(n, 1n+p), next: {Floors(p) == True{} : Bool} -> Li.Le(n, p) -> {Floor(Gr.U(n)) == Gr.U(T.Wide(n)) : U32}) -> {Floor(Gr.U(n)) == Gr.U(T.Wide(n)) : U32}:
  match b:
    case True{}:
      %Equal.sym(Nat, n, 1n+p, K.eq.nat(n, 1n+p, e)) : {Floor(Gr.U(_)) == Gr.U(T.Wide(_)) : U32}
      No.eq.of(Floor(Gr.U(1n+p)), Gr.U(T.Wide(1n+p)), K.and.l(U32.is_eq(Floor(Gr.U(1n+p)), Gr.U(T.Wide(1n+p))), Floors(p), a))
    case False{}:
      next(K.and.r(U32.is_eq(Floor(Gr.U(1n+p)), Gr.U(T.Wide(1n+p))), Floors(p), a))(K.lt.le(n, 1n+p, K.lt.before(n, 1n+p, K.le.lt(n, 2n+p, h), e)))

def floor.in(k: Nat, +n: Nat, +p1: Li.Le(1n, n), a: {Floors(k) == True{} : Bool}, h: Li.Le(n, k)) -> {Floor(Gr.U(n)) == Gr.U(T.Wide(n)) : U32}:
  match k:
    case 0n:
      K.ff({Floor(Gr.U(n)) == Gr.U(T.Wide(n)) : U32}, K.le.trans(1n, n, 0n, p1, h))
    case 1n+(+p):
      floor.if(Nat.is_eq(n, 1n+p), p, n, {==}, a, h, b => g => floor.in(p, n, p1, b, g))

# at most 64 of them
def Most(q: Bool, +n: Nat) -> U32:
  Bool.pick(U32, q, Gr.U(n), 64)

# computed with no variable: with one, the kernel computes each part again wherever it stands
def floors.all() -> {Floors(64n) == True{} : Bool}:
  {==}

def floor.top() -> {Floor(64) == Gr.U(64n) : U32}:
  {==}

def floor(q: Bool, +n: Nat, +p1: Li.Le(1n, n), +f: {N.fits(Nu.n32(), n) == True{} : Bool}, +e: {Nat.is_lt(n, 64n) == q : Bool}) -> {Floor(Most(q, n)) == Gr.U(T.Wide(n)) : U32}:
  match q:
    case True{}:
      floor.in(64n, n, p1, floors.all(), K.lt.weak(n, 64n, e))
    case False{}:
      %Equal.sym(Nat, T.Wide(n), 64n, wide.big(n, f, K.lt.not(n, 64n, e))) : {Floor(64) == Gr.U(_) : U32}
      floor.top()

# The code
# --------

def op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +a: U32, +b: U32, +r: U32, hx: {Me.Exp.eval(x, n, vs, bs) == Some{a} : Maybe<&2, U32>}, hy: {Me.Exp.eval(y, n, vs, bs) == Some{b} : Maybe<&2, U32>}, h: {Me.Bin.eval(o, a, b) == Some{r} : Maybe<&2, U32>}) ->
    {Me.Exp.eval(Sh.Exp.op{o, x, y}, n, vs, bs) == Some{r} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, vs, bs), Some{a}, hx) : {Maybe.bind(&2, U32, U32, _, +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), v => Me.Bin.eval(o, u, v))) == Some{r} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, bs), Some{b}, hy) : {Maybe.bind(&2, U32, U32, _, v => Me.Bin.eval(o, a, v)) == Some{r} : Maybe<&2, U32>}
  h

def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, y), bs)) == Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs) : Maybe<&2, Me.St>}
  {==}

# the same, with the code and the variables under their own names: the kernel then compares names and runs nothing
def let(+i: U32, +e: Sh.Exp, +d: Sh.Code, +c: Sh.Code, +n: U32, +vs: Xs(), +ws: Xs(), +bs: Mm.Buffers, +x: U32, ec: {c == Sh.Code.set{i, e, d} : Sh.Code}, ew: {Me.With(U32, vs, i, 0, x) == ws : Xs()}, h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) ->
    {Me.Code.run(c, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, ws, bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, c, Sh.Code.set{i, e, d}, ec) : {Me.Code.run(_, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, ws, bs) : Maybe<&2, Me.St>}
  %ew : {Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, _, bs) : Maybe<&2, Me.St>}
  set(i, e, d, n, vs, bs, x, h)

def end(m: Maybe<&2, Me.St>) -> {Me.St.then(m, ws => cs => Some{Me.St{ws, cs}}) == m : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{ws, cs}}:
      {==}

def when.bit(q: Bool, +a: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) ->
    {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(Me.Bit(q), 0), Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Some{Me.St{ws, cs}}) == Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}) : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      end(Me.Code.run(a, n, 0, 0, vs, bs))
    case False{}:
      {==}

def when(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +q: Bool, h: {Me.Exp.eval(t, n, vs, bs) == Some{Me.Bit(q)} : Maybe<&2, U32>}) -> {Me.Code.run(G.When(t, a), n, 0, 0, vs, bs) == Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{Me.Bit(q)}, h) :
    {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}), ws => cs => Some{Me.St{ws, cs}})) == Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{vs, bs}}) : Maybe<&2, Me.St>}
  when.bit(q, a, n, vs, bs)

# whether control has room
def pitch(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(G.Group.pitch(), n, vs, bs) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}:
  op(Sh.Bin.add{}, G.K(256), Ma.Shl(Sh.Exp.at{3, G.K(4)}, 5), n, vs, bs, 256, O.Left(Gr.U(two), 5n), Gr.U(Sl.Slice.size(two)), {==},
    op(Sh.Bin.shl{}, Sh.Exp.at{3, G.K(4)}, G.K(5), n, vs, bs, Gr.U(two), 5, O.Left(Gr.U(two), 5n), got, {==}, Wo.shl(Gr.U(two), 5)), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(256, O.Left(Gr.U(two), 5n)), Gr.U(Sl.Slice.size(two)), Sl.size.word(two)))

def Need(+two: Nat) -> Nat:
  Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)

def Need.exp() -> Sh.Exp:
  Ma.Add(Ma.Mul(G.K(G.Lanes()), G.Group.pitch()), G.K(G.Lanes()))

def need(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Need.exp(), n, vs, bs) == Some{Gr.U(Need(two))} : Maybe<&2, U32>}:
  +s = Sl.Slice.size(two)
  op(Sh.Bin.add{}, Ma.Mul(G.K(G.Lanes()), G.Group.pitch()), G.K(G.Lanes()), n, vs, bs, Gr.U(Nat.mul(64n, s)), 64, Gr.U(Need(two)),
    op(Sh.Bin.mul{}, G.K(G.Lanes()), G.Group.pitch(), n, vs, bs, 64, Gr.U(s), Gr.U(Nat.mul(64n, s)), {==}, pitch(n, vs, bs, two, got), Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(64, Gr.U(s)), Gr.U(Nat.mul(64n, s)), P.mul(64n, s, {==}))),
    {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(Nat.mul(64n, s)), 64), Gr.U(Need(two)), Equal.sym(U32, Gr.U(Need(two)), U32.add(Gr.U(Nat.mul(64n, s)), 64), Gr.nat(Nat.mul(64n, s), 64n))))

def ge.cmp(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Me.Bit(Cmp.is_ge(c)) == 1 : U32}:
  %Equal.sym(Bool, Cmp.is_ge(c), True{}, h) : {Me.Bit(_) == 1 : U32}
  {==}

def ge.nat(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({Cmp.is_ge(Nat.cmp(0n, 1n+q)) == True{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      ge.nat(p, q, h)

def room(+size: U32, +a: Nat, +h: Li.Le(a, U32.to_nat(size))) -> {U32.is_ge(size, Gr.U(a)) == True{} : Bool}:
  +f = {N.fits.le(Nu.n32(), a, U32.to_nat(size), h, Nt.to.fits(size)) : {N.fits(Nu.n32(), a) == True{} : Bool}}
  %Equal.sym(Cmp, U32.cmp(size, Gr.U(a)), Nat.cmp(U32.to_nat(size), U32.to_nat(Gr.U(a))), Nt.cmp.to(size, Gr.U(a))) : {Cmp.is_ge(_) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(Gr.U(a)), a, N.fits.eq(Nu.n32(), a, f)) : {Cmp.is_ge(Nat.cmp(U32.to_nat(size), _)) == True{} : Bool}
  ge.nat(U32.to_nat(size), a, h)

def lt.word(+a: Nat, +b: Nat, +fa: {N.fits(Nu.n32(), a) == True{} : Bool}, +fb: {N.fits(Nu.n32(), b) == True{} : Bool}) -> {U32.is_lt(Gr.U(a), Gr.U(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Cmp.is_lt(Nat.cmp(a, b)), Nat.is_lt(a, b), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), No.cmp(Nu.n32(), a, b, fa, fb)), K.lt.cmp(a, b))

def Room.exp() -> Sh.Exp:
  Ma.Ge(G.V(U32.inc(G.Vars())), Need.exp())

def on(+n: Nat, +size: U32, +l: U32, +two: Nat, +bs: Mm.Buffers, got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, h: Li.Le(Need(two), U32.to_nat(size))) -> {Me.Exp.eval(Room.exp(), l, T.Vars(n, size), bs) == Some{1} : Maybe<&2, U32>}:
  +vs = T.Vars(n, size)
  op(Sh.Bin.ge{}, G.V(U32.inc(G.Vars())), Need.exp(), l, vs, bs, size, Gr.U(Need(two)), 1, {==}, need(l, vs, bs, two, got),
    Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_ge(size, Gr.U(Need(two))), True{}, room(size, Need(two), h)))

# how many
def Vs(+n: Nat, +size: U32) -> Xs():
  Me.With(U32, T.Vars(n, size), G.On(), 0, 1)

def With.w(+n: Nat, +size: U32, +x: U32) -> Xs():
  Me.With(U32, Vs(n, size), G.Vars(), 0, x)

def Most.exp() -> Sh.Exp:
  G.Pick(G.V(G.On()), G.Pick(Ma.Lt(G.Width(), G.K(G.Lanes())), G.Width(), G.K(G.Lanes())), G.K(1))

def most.pick(b: Bool, +x: U32) -> {Some{Me.Pick(1, Me.Pick(Me.Bit(b), x, 64), 1)} == Some{Bool.pick(U32, b, x, 64)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def most(+n: Nat, +size: U32, +l: U32, +bs: Mm.Buffers, +f: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {Me.Exp.eval(Most.exp(), l, Vs(n, size), bs) == Some{Most(Nat.is_lt(n, 64n), n)} : Maybe<&2, U32>}:
  %lt.word(n, 64n, f, {==}) : {Me.Exp.eval(Most.exp(), l, Vs(n, size), bs) == Some{Most(_, n)} : Maybe<&2, U32>}
  most.pick(U32.is_lt(Gr.U(n), 64), Gr.U(n))

def up(+n: Nat, +size: U32, +l: U32, +bs: Mm.Buffers, +x: U32, +k: U32, +e: {Me.Bin.eval(Sh.Bin.shr{}, x, k) == Some{O.Right(x, U32.to_nat(k))} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Join(G.V(G.Vars()), Ma.Shr(G.V(G.Vars()), k)), l, With.w(n, size, x), bs) == Some{Up(x, U32.to_nat(k))} : Maybe<&2, U32>}:
  +vs = With.w(n, size, x)
  op(Sh.Bin.or{}, G.V(G.Vars()), Ma.Shr(G.V(G.Vars()), k), l, vs, bs, x, O.Right(x, U32.to_nat(k)), Up(x, U32.to_nat(k)), {==}, op(Sh.Bin.shr{}, G.V(G.Vars()), G.K(k), l, vs, bs, x, k, O.Right(x, U32.to_nat(k)), {==}, {==}, e), {==})

def again(+n: Nat, +size: U32, +x: U32, +y: U32) -> {Me.With(U32, With.w(n, size, x), G.Vars(), 0, y) == With.w(n, size, y) : Xs()}:
  {==}

def floors(+n: Nat, +size: U32, +l: U32, +bs: Mm.Buffers, +x: U32, +d: Sh.Code) -> {Me.Code.run(G.Floor(G.Vars(), d), l, 0, 0, With.w(n, size, x), bs) == Me.Code.run(d, l, 0, 0, With.w(n, size, Floor(x)), bs) : Maybe<&2, Me.St>}:
  +v = G.Vars()
  +x1 = Up(x, 1n)
  +x2 = Up(x1, 2n)
  +x3 = Up(x2, 4n)
  +e4 = Ma.Shr(Ma.Add(G.V(v), G.K(1)), 1)
  +d4 = Ma.Let(v, e4, d)
  +e3 = Ma.Join(G.V(v), Ma.Shr(G.V(v), 4))
  +d3 = Ma.Let(v, e3, d4)
  +e2 = Ma.Join(G.V(v), Ma.Shr(G.V(v), 2))
  +d2 = Ma.Let(v, e2, d3)
  +e1 = Ma.Join(G.V(v), Ma.Shr(G.V(v), 1))
  +last = Me.Code.run(d, l, 0, 0, With.w(n, size, Floor(x)), bs)
  +r1 = Me.Code.run(d2, l, 0, 0, With.w(n, size, x1), bs)
  +r2 = Me.Code.run(d3, l, 0, 0, With.w(n, size, x2), bs)
  +r3 = Me.Code.run(d4, l, 0, 0, With.w(n, size, x3), bs)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Floor(v, d), l, 0, 0, With.w(n, size, x), bs), r1, last, let(v, e1, d2, G.Floor(v, d), l, With.w(n, size, x), With.w(n, size, x1), bs, x1, {==}, again(n, size, x, x1), up(n, size, l, bs, x, 1, Wo.shr(x, 1))),
    Equal.trans(Maybe<&2, Me.St>, r1, r2, last, let(v, e2, d3, d2, l, With.w(n, size, x1), With.w(n, size, x2), bs, x2, {==}, again(n, size, x1, x2), up(n, size, l, bs, x1, 2, Wo.shr(x1, 2))),
      Equal.trans(Maybe<&2, Me.St>, r2, r3, last, let(v, e3, d4, d3, l, With.w(n, size, x2), With.w(n, size, x3), bs, x3, {==}, again(n, size, x2, x3), up(n, size, l, bs, x2, 4, Wo.shr(x2, 4))),
        let(v, e4, d, d4, l, With.w(n, size, x3), With.w(n, size, Floor(x)), bs, Floor(x), {==}, again(n, size, x3, Floor(x)), op(Sh.Bin.shr{}, Ma.Add(G.V(v), G.K(1)), G.K(1), l, With.w(n, size, x3), bs, U32.add(x3, 1), 1, Floor(x), {==}, {==}, Wo.shr(U32.add(x3, 1), 1))))))

def wide.le(+n: Nat) -> Li.Le(T.Wide(n), 64n):
  Mx.min.l(64n, Nat.pow(2n, U32.log2(Gr.U(n))))

def In(+d: Sh.Code) -> Sh.Code:
  G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), T.Body(d))

def began(+n: Nat, +size: U32) -> {With.w(n, size, Gr.U(T.Wide(n))) == T.Began(n, size) : Xs()}:
  {==}

def widens.of(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +l: Nat, +d: Sh.Code, +hl: Li.Le(1n+l, n), +p1: Li.Le(1n, n), +f: {N.fits(Nu.n32(), n) == True{} : Bool}, +hs: Li.Le(Need(two), U32.to_nat(size)), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) ->
    {Me.Code.run(G.Group.wide(d), Gr.U(l), 0, 0, T.Vars(n, size), bs) == Bool.pick(Maybe<&2, Me.St>, Nat.is_lt(l, T.Wide(n)), Me.Code.run(T.Body(d), Gr.U(l), 0, 0, T.Began(n, size), bs), Some{Me.St{T.Began(n, size), bs}}) : Maybe<&2, Me.St>}:
  +u = Gr.U(l)
  +w = T.Wide(n)
  +q = Nat.is_lt(n, 64n)
  +x = Most(q, n)
  +fl = G.Floor(G.Vars(), In(d))
  +c1 = Ma.Let(G.Vars(), Most.exp(), fl)
  +want = Bool.pick(Maybe<&2, Me.St>, Nat.is_lt(l, w), Me.Code.run(T.Body(d), u, 0, 0, T.Began(n, size), bs), Some{Me.St{T.Began(n, size), bs}})
  +r1 = Me.Code.run(c1, u, 0, 0, Vs(n, size), bs)
  +r2 = Me.Code.run(fl, u, 0, 0, With.w(n, size, x), bs)
  +r3 = Me.Code.run(In(d), u, 0, 0, T.Began(n, size), bs)
  +e5 = {(%began(n, size) : {r2 == Me.Code.run(In(d), u, 0, 0, _, bs) : Maybe<&2, Me.St>}; %floor(q, n, p1, f, {==}) : {r2 == Me.Code.run(In(d), u, 0, 0, With.w(n, size, _), bs) : Maybe<&2, Me.St>}; floors(n, size, u, bs, x, In(d))) : {r2 == r3 : Maybe<&2, Me.St>}}
  +fo = {N.fits.le(Nu.n32(), l, n, K.le.trans(l, 1n+l, n, K.le.succ(l, l, K.le.refl(l)), hl), f) : {N.fits(Nu.n32(), l) == True{} : Bool}}
  +fw = {N.fits.le(Nu.n32(), w, 64n, wide.le(n), {==}) : {N.fits(Nu.n32(), w) == True{} : Bool}}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.wide(d), u, 0, 0, T.Vars(n, size), bs), r1, want, let(G.On(), Room.exp(), c1, G.Group.wide(d), u, T.Vars(n, size), Vs(n, size), bs, 1, {==}, {==}, on(n, size, u, two, bs, got, hs)),
    Equal.trans(Maybe<&2, Me.St>, r1, r2, want, let(G.Vars(), Most.exp(), fl, c1, u, Vs(n, size), With.w(n, size, x), bs, x, {==}, {==}, most(n, size, u, bs, f)),
      Equal.trans(Maybe<&2, Me.St>, r2, r3, want, e5,
        when(Ma.Lt(Sh.Exp.lane{}, G.Width()), T.Body(d), u, T.Began(n, size), bs, Nat.is_lt(l, w), Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_lt(u, Gr.U(w)), Nat.is_lt(l, w), lt.word(l, w, fo, fw))))))

def widens.split(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +l: Nat, +d: Sh.Code, +hl: Li.Le(1n+l, n), fi: T.Fits(n, size, two, bs)) ->
    {Me.Code.run(G.Group.wide(d), Gr.U(l), 0, 0, T.Vars(n, size), bs) == Bool.pick(Maybe<&2, Me.St>, Nat.is_lt(l, T.Wide(n)), Me.Code.run(T.Body(d), Gr.U(l), 0, 0, T.Began(n, size), bs), Some{Me.St{T.Began(n, size), bs}}) : Maybe<&2, Me.St>}:
  match fi:
    case (+p1, (+f, (+hs, +got))):
      widens.of(n, size, two, bs, l, d, hl, p1, f, hs, got)

def widens() -> T.Widens():
  +n => +size => +two => +bs => +l => +d => +hl => fi => widens.split(n, size, two, bs, l, d, hl, fi)

# A lane that takes no part
# -------------------------

def loop.no(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, h: {Me.Exp.eval(t, n, vs, bs) == Some{0} : Maybe<&2, U32>}) -> {Lo.Loop.run(k, t, b, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  match k:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{0}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}})) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{0}, h) :
        {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, bs}})) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
      {==}

# a shader whose three parts do nothing on this lane
def three(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: Xs(), +ws: Xs(), +bs: Mm.Buffers, ha: {Me.Code.run(a, n, 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}, hl: {Lo.Loop.run(k, t, b, n, ws, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}, hc: {Me.Code.run(c, n, 0, 0, ws, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}) ->
    {Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(k, t, b, n, us, ds)), us => ds => Me.Code.run(c, n, 0, 0, us, ds)) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{ws, bs}}, ha) : {Me.St.then(Me.St.then(_, us => ds => Lo.Loop.run(k, t, b, n, us, ds)), us => ds => Me.Code.run(c, n, 0, 0, us, ds)) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(k, t, b, n, ws, bs), Some{Me.St{ws, bs}}, hl) : {Me.St.then(_, us => ds => Me.Code.run(c, n, 0, 0, us, ds)) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}
  hc

def Start.code() -> Sh.Code:
  Ma.Let(G.Me(), Sh.Exp.lane{}, Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Ma.Let(G.Turns(), Sh.Exp.at{0, G.K(2)}, G.Group.slice(G.Group.start()))))

def End.code() -> Sh.Code:
  G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()))

def over(l: Nat) -> {False{} == Nat.is_le(1n+l, l) : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      over(p)

def lt.false(b: Bool, +l: Nat, +w: Nat, +e: {Nat.is_lt(l, w) == b : Bool}, h: Li.Le(w, l)) -> {Nat.is_lt(l, w) == False{} : Bool}:
  match b:
    case True{}:
      K.ff({Nat.is_lt(l, w) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(1n+l, l), True{}, over(l), K.le.trans(1n+l, w, l, K.lt.le(l, w, e), h)))
    case False{}:
      e

def rests.of(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +l: Nat, +k: Nat, +hw: Li.Le(T.Wide(n), l), +hl: Li.Le(1n+l, n), +p1: Li.Le(1n, n), +f: {N.fits(Nu.n32(), n) == True{} : Bool}, +hs: Li.Le(Need(two), U32.to_nat(size)), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) ->
    {T.Alone(G.Group.shader(), T.Vars(n, size), k, Gr.U(l), bs) == Some{Me.St{T.Began(n, size), bs}} : Maybe<&2, Me.St>}:
  +u = Gr.U(l)
  +w = T.Wide(n)
  +ws = T.Began(n, size)
  +no = {lt.false(Nat.is_lt(l, w), l, w, {==}, hw) : {Nat.is_lt(l, w) == False{} : Bool}}
  +fo = {N.fits.le(Nu.n32(), l, n, K.le.trans(l, 1n+l, n, K.le.succ(l, l, K.le.refl(l)), hl), f) : {N.fits(Nu.n32(), l) == True{} : Bool}}
  +fw = {N.fits.le(Nu.n32(), w, 64n, wide.le(n), {==}) : {N.fits(Nu.n32(), w) == True{} : Bool}}
  three(G.Group.wide(Start.code()), G.V(Ma.Run()), G.Group.slice(G.Group.pass()), End.code(), k, u, T.Vars(n, size), ws, bs,
    (%no : {Me.Code.run(G.Group.wide(Start.code()), u, 0, 0, T.Vars(n, size), bs) == Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(T.Body(Start.code()), u, 0, 0, ws, bs), Some{Me.St{ws, bs}}) : Maybe<&2, Me.St>}; widens.of(n, size, two, bs, l, Start.code(), hl, p1, f, hs, got)),
    loop.no(k, G.V(Ma.Run()), G.Group.slice(G.Group.pass()), u, ws, bs, {==}),
    when(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()), u, ws, bs, False{}, Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_lt(u, Gr.U(w)), False{}, Equal.trans(Bool, U32.is_lt(u, Gr.U(w)), Nat.is_lt(l, w), False{}, lt.word(l, w, fo, fw), no))))

def rests.split(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +l: Nat, +k: Nat, +hw: Li.Le(T.Wide(n), l), +hl: Li.Le(1n+l, n), fi: T.Fits(n, size, two, bs)) -> {T.Alone(G.Group.shader(), T.Vars(n, size), k, Gr.U(l), bs) == Some{Me.St{T.Began(n, size), bs}} : Maybe<&2, Me.St>}:
  match fi:
    case (+p1, (+f, (+hs, +got))):
      rests.of(n, size, two, bs, l, k, hw, hl, p1, f, hs, got)

def rests() -> T.Rests():
  +n => +size => +two => +bs => +l => +k => +hw => +hl => fi => rests.split(n, size, two, bs, l, k, hw, hl, fi)

# so many lanes as the statements on the banks say: 2 to one of the numbers up to 6
def Power(+w: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2(Li.Le(c, 6n), {w == Bn.Pow(c) : Nat})>

def power(k: Nat) -> Power(Nat.min(64n, Nat.pow(2n, k))):
  match k:
    case 0n:
      (0n, ({==}, {==}))
    case 1n:
      (1n, ({==}, {==}))
    case 2n:
      (2n, ({==}, {==}))
    case 3n:
      (3n, ({==}, {==}))
    case 4n:
      (4n, ({==}, {==}))
    case 5n:
      (5n, ({==}, {==}))
    case 6n+(+p):
      (6n, ({==}, min.of(64n, Nat.pow(2n, 6n+p), six(p))))

def wide.power(+n: Nat) -> Power(T.Wide(n)):
  power(U32.log2(Gr.U(n)))
