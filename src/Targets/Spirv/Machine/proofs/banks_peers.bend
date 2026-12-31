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
import ./places.bend as P
import ./banks_text.bend as T
import ./banks_run.bend as R

# What a lane does before it knows the bank
# =========================================

def Xs() -> Data:
  List<&2, U32>

# Its highest bit
# ---------------

def Up(+x: U32, +n: Nat) -> U32:
  U32.or(x, O.Right(x, n))

def Fill(+x: U32) -> U32:
  Up(Up(Up(Up(Up(x, 1n), 2n), 4n), 8n), 16n)

def Top(+x: U32) -> U32:
  U32.xor(Fill(x), O.Right(Fill(x), 1n))

def Tops(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      U32.is_eq(Top(Gr.U(p)), T.Highest(p)) && Tops(p)

def top.pick(b: Bool, +p: Nat, +l: Nat, +e: {Nat.is_eq(l, p) == b : Bool}, +a: {U32.is_eq(Top(Gr.U(p)), T.Highest(p)) && Tops(p) == True{} : Bool}, h: Li.Le(1n+l, 1n+p), next: {Tops(p) == True{} : Bool} -> Li.Le(1n+l, p) -> {Top(Gr.U(l)) == T.Highest(l) : U32}) -> {Top(Gr.U(l)) == T.Highest(l) : U32}:
  match b:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, e)) : {Top(Gr.U(_)) == T.Highest(_) : U32}
      No.eq.of(Top(Gr.U(p)), T.Highest(p), K.and.l(U32.is_eq(Top(Gr.U(p)), T.Highest(p)), Tops(p), a))
    case False{}:
      next(K.and.r(U32.is_eq(Top(Gr.U(p)), T.Highest(p)), Tops(p), a))(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), e)))

def top.in(k: Nat, +l: Nat, a: {Tops(k) == True{} : Bool}, h: Li.Le(1n+l, k)) -> {Top(Gr.U(l)) == T.Highest(l) : U32}:
  match k:
    case 0n:
      K.ff({Top(Gr.U(l)) == T.Highest(l) : U32}, h)
    case 1n+(+p):
      top.pick(Nat.is_eq(l, p), p, l, {==}, a, h, b => g => top.in(p, l, b, g))

# The word of its clock
# ---------------------

def Clock.of(+m: Maybe<&2, U32>, +l: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, a => Some{O.Left(a, 5n)}), b => Some{U32.add(256, b)}), b => Some{U32.mul(l, b)}), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, a => Some{O.Left(a, 5n)}), b => Some{U32.add(151, b)}), b => Some{U32.add(a, b)}))

def clock.is(+l: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers) -> {L.Ev(T.Clock(), l, us, vs, bs) == Clock.of(Me.Read(bs, 3, 4), l) : Maybe<&2, U32>}:
  {==}

# 151 and the frames are the word 23 behind the machine
def past(+two: Nat) -> {U32.add(151, O.Left(Gr.U(two), 5n)) == U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(23n)) : U32}:
  +x = O.Left(Gr.U(two), 5n)
  +k = Gr.U(Sl.Slice.links(two))
  Equal.trans(U32, U32.add(151, x), U32.sub(U32.add(256, x), 105), U32.add(k, Gr.U(23n)), Gr.eq(Nil{}, [x], Gr.G.a{Gr.G.k{151}, Gr.G.v{0n}}, Gr.G.s{Gr.G.a{Gr.G.k{256}, Gr.G.v{0n}}, Gr.G.k{105}}, {==}),
    (%Equal.sym(U32, U32.add(256, x), Gr.U(Sl.Slice.size(two)), Sl.size.word(two)) : {U32.sub(_, 105) == U32.add(k, Gr.U(23n)) : U32};
     %Equal.sym(U32, Gr.U(Nat.add(128n, Sl.Slice.links(two))), U32.add(Gr.U(128n), k), Gr.nat(128n, Sl.Slice.links(two))) : {U32.sub(_, 105) == U32.add(k, Gr.U(23n)) : U32};
     Gr.eq(Nil{}, [k], Gr.G.s{Gr.G.a{Gr.G.k{128}, Gr.G.v{0n}}, Gr.G.k{105}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{23}}, {==})))

def clock(+l: Nat, +two: Nat, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +sl: S.Small(l), +h: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {L.Ev(T.Clock(), Gr.U(l), us, vs, bs) == Some{P.At(l, two, 23n)} : Maybe<&2, U32>}:
  +a = P.At(l, two, 23n)
  %Equal.sym(Maybe<&2, U32>, L.Ev(T.Clock(), Gr.U(l), us, vs, bs), Clock.of(Me.Read(bs, 3, 4), Gr.U(l)), clock.is(Gr.U(l), us, vs, bs)) : {_ == Some{a} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 3, 4), Some{Gr.U(two)}, h) : {Clock.of(_, Gr.U(l)) == Some{a} : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(151, O.Left(Gr.U(two), 5n)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(23n)), past(two)) : {Some{U32.add(U32.mul(Gr.U(l), P.Size(two)), _)} == Some{a} : Maybe<&2, U32>}
  %Equal.sym(U32, U32.mul(Gr.U(l), P.Size(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), P.start(l, two, sl)) : {Some{U32.add(_, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(23n)))} == Some{a} : Maybe<&2, U32>}
  R.mine(l, two, 23n)

# The run
# -------

def Fills(+i: U32, +x: U32, +us: L.Sets()) -> L.Sets():
  +x1 = Up(x, 1n)
  +x2 = Up(x1, 2n)
  +x3 = Up(x2, 4n)
  +x4 = Up(x3, 8n)
  +x5 = Up(x4, 16n)
  Con{L.Known{i, x5}, Con{L.Known{i, x4}, Con{L.Known{i, x3}, Con{L.Known{i, x2}, Con{L.Known{i, x1}, Con{L.Known{i, x}, us}}}}}}

def More(+i: U32) -> Sh.Code:
  Pr.Bits.spread(i, 1, Pr.Bits.spread(i, 2, Pr.Bits.spread(i, 4, Pr.Bits.spread(i, 8, Pr.Bits.spread(i, 16, Ma.End())))))

def Last() -> Sh.Exp:
  Ma.Sub(Ma.Sub(G.Width(), Ma.K(1)), Sh.Exp.lane{})

def Advance() -> Sh.Exp:
  Ma.Xor(Ma.V(30), Ma.Join(Ma.V(28), Ma.V(29)))

def End.code() -> Sh.Code:
  Ma.Put(0, T.Clock(), Advance(), Ma.End())

def Clocks() -> Sh.Code:
  Ma.Let(30, Sh.Exp.at{0, T.Clock()}, End.code())

# the sets after the variable 29 has its first value, up to the clock
def Mid.then(d: Sh.Code) -> Sh.Code:
  Pr.Bits.spread(29, 1, Pr.Bits.spread(29, 2, Pr.Bits.spread(29, 4, Pr.Bits.spread(29, 8, Pr.Bits.spread(29, 16, Ma.Let(29, Ma.And(Ma.V(29), Ma.Xor(Ma.V(28), Ma.K(U32.not(0)))), Ma.Let(28, Ma.Xor(Ma.V(28), Ma.Shr(Ma.V(28), 1)), d)))))))

def Start.then(d: Sh.Code) -> Sh.Code:
  Pr.Bits.fill(28, Sh.Exp.lane{}, d)

def Code() -> Sh.Code:
  Start.then(Ma.Let(29, Last(), Mid.then(Clocks())))

def code.is() -> {Code() == Pr.Peer.begin(G.Width(), T.Clock(), Ma.End()) : Sh.Code}:
  {==}

def Mids(+l: U32, +c: U32) -> L.Sets():
  Con{L.Known{28, Top(l)}, Con{L.Known{29, U32.and(Fill(c), U32.xor(Fill(l), U32.not(0)))}, Fills(29, c, Fills(28, l, Nil{}))}}

def start.run(+d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs)) -> {Me.Code.run(Start.then(d), n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, L.Puts(Fills(28, n, Nil{}), vs), bs) : Maybe<&2, Me.St>}:
  +u0 : L.Sets() = Nil{}
  +u1 : L.Sets() = Con{L.Known{28, n}, u0}
  +u2 : L.Sets() = Con{L.Known{28, Up(n, 1n)}, u1}
  +u3 : L.Sets() = Con{L.Known{28, Up(Up(n, 1n), 2n)}, u2}
  +u4 : L.Sets() = Con{L.Known{28, Up(Up(Up(n, 1n), 2n), 4n)}, u3}
  +u5 : L.Sets() = Con{L.Known{28, Up(Up(Up(Up(n, 1n), 2n), 4n), 8n)}, u4}
  +u6 : L.Sets() = Con{L.Known{28, Up(Up(Up(Up(Up(n, 1n), 2n), 4n), 8n), 16n)}, u5}
  +k6 = d
  +k5 = Ma.Let(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 16)), k6)
  +k4 = Ma.Let(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 8)), k5)
  +k3 = Ma.Let(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 4)), k4)
  +k2 = Ma.Let(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 2)), k3)
  +k1 = Ma.Let(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 1)), k2)
  +k0 = Ma.Let(28, Sh.Exp.lane{}, k1)
  +end = Me.Code.run(d, n, 0, 0, L.Puts(u6, vs), bs)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k0, n, 0, 0, L.Puts(u0, vs), bs), Me.Code.run(k1, n, 0, 0, L.Puts(u1, vs), bs), end, L.set(28, Sh.Exp.lane{}, k1, n, u0, vs, bs, n, r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k1, n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(k2, n, 0, 0, L.Puts(u2, vs), bs), end, L.set(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 1)), k2, n, u1, vs, bs, Up(n, 1n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k2, n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(k3, n, 0, 0, L.Puts(u3, vs), bs), end, L.set(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 2)), k3, n, u2, vs, bs, Up(Up(n, 1n), 2n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k3, n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(k4, n, 0, 0, L.Puts(u4, vs), bs), end, L.set(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 4)), k4, n, u3, vs, bs, Up(Up(Up(n, 1n), 2n), 4n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k4, n, 0, 0, L.Puts(u4, vs), bs), Me.Code.run(k5, n, 0, 0, L.Puts(u5, vs), bs), end, L.set(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 8)), k5, n, u4, vs, bs, Up(Up(Up(Up(n, 1n), 2n), 4n), 8n), r, {==}, {==}),
    L.set(28, Ma.Join(Ma.V(28), Ma.Shr(Ma.V(28), 16)), k6, n, u5, vs, bs, Up(Up(Up(Up(Up(n, 1n), 2n), 4n), 8n), 16n), r, {==}, {==}))))))

def mid.run(+d: Sh.Code, +n: U32, +c: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs)) -> {Me.Code.run(Mid.then(d), n, 0, 0, L.Puts(Con{L.Known{29, c}, Fills(28, n, Nil{})}, vs), bs) == Me.Code.run(d, n, 0, 0, L.Puts(Mids(n, c), vs), bs) : Maybe<&2, Me.St>}:
  +u0 : L.Sets() = Con{L.Known{29, c}, Fills(28, n, Nil{})}
  +u1 : L.Sets() = Con{L.Known{29, Up(c, 1n)}, u0}
  +u2 : L.Sets() = Con{L.Known{29, Up(Up(c, 1n), 2n)}, u1}
  +u3 : L.Sets() = Con{L.Known{29, Up(Up(Up(c, 1n), 2n), 4n)}, u2}
  +u4 : L.Sets() = Con{L.Known{29, Up(Up(Up(Up(c, 1n), 2n), 4n), 8n)}, u3}
  +u5 : L.Sets() = Con{L.Known{29, Up(Up(Up(Up(Up(c, 1n), 2n), 4n), 8n), 16n)}, u4}
  +u6 : L.Sets() = Con{L.Known{29, U32.and(Fill(c), U32.xor(Fill(n), U32.not(0)))}, u5}
  +u7 : L.Sets() = Con{L.Known{28, Top(n)}, u6}
  +k7 = d
  +k6 = Ma.Let(28, Ma.Xor(Ma.V(28), Ma.Shr(Ma.V(28), 1)), k7)
  +k5 = Ma.Let(29, Ma.And(Ma.V(29), Ma.Xor(Ma.V(28), Ma.K(U32.not(0)))), k6)
  +k4 = Ma.Let(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 16)), k5)
  +k3 = Ma.Let(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 8)), k4)
  +k2 = Ma.Let(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 4)), k3)
  +k1 = Ma.Let(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 2)), k2)
  +k0 = Ma.Let(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 1)), k1)
  +end = Me.Code.run(d, n, 0, 0, L.Puts(u7, vs), bs)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k0, n, 0, 0, L.Puts(u0, vs), bs), Me.Code.run(k1, n, 0, 0, L.Puts(u1, vs), bs), end, L.set(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 1)), k1, n, u0, vs, bs, Up(c, 1n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k1, n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(k2, n, 0, 0, L.Puts(u2, vs), bs), end, L.set(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 2)), k2, n, u1, vs, bs, Up(Up(c, 1n), 2n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k2, n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(k3, n, 0, 0, L.Puts(u3, vs), bs), end, L.set(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 4)), k3, n, u2, vs, bs, Up(Up(Up(c, 1n), 2n), 4n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k3, n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(k4, n, 0, 0, L.Puts(u4, vs), bs), end, L.set(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 8)), k4, n, u3, vs, bs, Up(Up(Up(Up(c, 1n), 2n), 4n), 8n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k4, n, 0, 0, L.Puts(u4, vs), bs), Me.Code.run(k5, n, 0, 0, L.Puts(u5, vs), bs), end, L.set(29, Ma.Join(Ma.V(29), Ma.Shr(Ma.V(29), 16)), k5, n, u4, vs, bs, Up(Up(Up(Up(Up(c, 1n), 2n), 4n), 8n), 16n), r, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(k5, n, 0, 0, L.Puts(u5, vs), bs), Me.Code.run(k6, n, 0, 0, L.Puts(u6, vs), bs), end, L.set(29, Ma.And(Ma.V(29), Ma.Xor(Ma.V(28), Ma.K(U32.not(0)))), k6, n, u5, vs, bs, U32.and(Fill(c), U32.xor(Fill(n), U32.not(0))), r, {==}, {==}),
    L.set(28, Ma.Xor(Ma.V(28), Ma.Shr(Ma.V(28), 1)), k7, n, u6, vs, bs, Top(n), r, {==}, {==})))))))

def Rest(+l: U32, +c: U32) -> U32:
  U32.and(Fill(c), U32.xor(Fill(l), U32.not(0)))

def Final(+l: U32, +c: U32, +x: U32) -> L.Sets():
  Con{L.Known{30, x}, Mids(l, c)}

def peers.run(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +w: U32, +x: U32, +sl: S.Small(l), +r: L.Room(vs), +hw: Bt.Vars.has(vs, G.Vars(), w), +ht: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hx: Bt.Slot.is(bs, two, l, 23n, x),
    +g: {Bt.Hold.go(bs, two, l, 23n, U32.xor(x, U32.or(Top(Gr.U(l)), Rest(Gr.U(l), U32.sub(U32.sub(w, 1), Gr.U(l)))))) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(Pr.Peer.begin(G.Width(), T.Clock(), Ma.End()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{L.Puts(Final(Gr.U(l), U32.sub(U32.sub(w, 1), Gr.U(l)), x), vs), cs}} : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +c = U32.sub(U32.sub(w, 1), n)
  +u1 = Fills(28, n, Nil{})
  +u2 : L.Sets() = Con{L.Known{29, c}, u1}
  +u3 = Mids(n, c)
  +us = Final(n, c, x)
  +m = Mid.then(Clocks())
  +end = {Some{Me.St{L.Puts(us, vs), cs}} : Maybe<&2, Me.St>}
  %code.is() : {Me.Code.run(_, n, 0, 0, vs, bs) == end : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(), n, 0, 0, vs, bs), Me.Code.run(Ma.Let(29, Last(), m), n, 0, 0, L.Puts(u1, vs), bs), end, start.run(Ma.Let(29, Last(), m), n, vs, bs, r),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Ma.Let(29, Last(), m), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(m, n, 0, 0, L.Puts(u2, vs), bs), end,
      L.set(29, Last(), m, n, u1, vs, bs, c, r, {==}, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Vars(), 0), Some{w}, hw) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Some{U32.sub(a, 1)}), a => Some{U32.sub(a, n)}) == Some{c} : Maybe<&2, U32>}; {==})),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(m, n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(Clocks(), n, 0, 0, L.Puts(u3, vs), bs), end, mid.run(Clocks(), n, c, vs, bs, r),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Clocks(), n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(End.code(), n, 0, 0, L.Puts(us, vs), bs), end,
          L.set(30, Sh.Exp.at{0, T.Clock()}, End.code(), n, u3, vs, bs, x, r, {==}, (%Equal.sym(Maybe<&2, U32>, L.Ev(T.Clock(), n, u3, vs, bs), Some{P.At(l, two, 23n)}, clock(l, two, u3, vs, bs, sl, ht)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Some{x} : Maybe<&2, U32>}; hx)),
          L.put(0, T.Clock(), Advance(), Ma.End(), n, us, vs, bs, P.At(l, two, 23n), U32.xor(x, U32.or(Top(n), Rest(n, c))), cs, r, {==}, clock(l, two, us, vs, bs, sl, ht), {==}, g)))))

def peers.of(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +w: U32, +x: U32, +h: Li.Le(1n+l, 64n), +r: L.Room(vs), +hw: Bt.Vars.has(vs, G.Vars(), w), +ht: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hx: Bt.Slot.is(bs, two, l, 23n, x)) ->
    Sigma<Xs(), ws => Sigma<U32, y => Bt.Vars.has(ws, Pr.Peer.parent_bit(), T.Highest(l)) & Bt.Vars.but([Pr.Peer.parent_bit(), Pr.Peer.children(), Pr.Peer.clock()], vs, ws) &
      (@+cs: Mm.Buffers -> {Bt.Hold.go(bs, two, l, 23n, y) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(Pr.Peer.begin(G.Width(), T.Clock(), Ma.End()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>})>>:
  +n = Gr.U(l)
  +c = U32.sub(U32.sub(w, 1), n)
  +us = Final(n, c, x)
  +sl = {K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), h), {==}) : S.Small(l)}
  (L.Puts(us, vs), (U32.xor(x, U32.or(Top(n), Rest(n, c))), ((%top.in(64n, l, {==}, h) : Bt.Vars.has(L.Puts(us, vs), Pr.Peer.parent_bit(), _); L.knows(us, vs, 28, Top(n), r, {==}, {==})),
    (L.but(us, [Pr.Peer.parent_bit(), Pr.Peer.children(), Pr.Peer.clock()], vs, r, {==}, {==}), +cs => +g => peers.run(vs, bs, cs, two, l, w, x, sl, r, hw, ht, hx, g)))))

def peers() -> T.Peers():
  +vs => +bs => +two => +l => +w => +x => h => +r => +hw => +ht => +hx => peers.of(vs, bs, two, l, w, x, K.lt.le(l, 64n, h), r, hw, ht, hx)
