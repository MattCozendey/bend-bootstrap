import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./places.bend as P
import ./words_board.bend as Wb
import ./joins.bend as J
import ./shown.bend as Sw

# A lane reads the board of one other lane
# ========================================

def Xs() -> Data:
  List<&2, U32>

def X(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

# what the lane knows after it has read the boards of i lanes from the lane ch on
def Known(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat) -> L.Sets():
  +zs = A.First(i, Bt.After(ch, xs))
  [L.Known{79, C.Col(0n, zs)}, L.Known{80, C.Col(2n, zs)}, L.Known{81, C.Col(3n, zs)}, L.Known{82, C.Col(4n, zs)}, L.Known{G.T2(), Bt.Pages(A.First(Nat.add(ch, i), xs), 0)}, L.Known{G.U0(), Bt.Full(A.First(Nat.add(ch, i), xs), 0)},
    L.Known{G.CH(), Gr.U(ch)}, L.Known{G.J(), Gr.U(List.length(&2, U32, xs))}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}]

def At(+vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat) -> Data:
  K.P2(L.Room(vs), L.Has.all(Known(l, two, b, xs, ch, i), vs))

def See.vars() -> Xs():
  [G.T(), G.T2(), G.U0(), 79, 80, 81, 82]

# The code in parts
# -----------------

def Bit.set(+v: U32, +k: U32, +i: U32) -> Sh.Exp:
  Ma.Join(G.V(v), Ma.Shl(Ma.And(Ma.Shr(G.V(G.T()), k), G.K(1)), i))

def Sum.code() -> Sh.Code:
  Ma.Let(G.T2(), Ma.Add(G.V(G.T2()), Ma.And(Ma.Shr(G.V(G.T()), 5), G.K(2047))), Ma.Let(G.U0(), Ma.Join(G.V(G.U0()), Ma.And(Ma.Shr(G.V(G.T()), 1), G.K(1))), Ma.End()))

def C4(+i: U32) -> Sh.Code:
  Ma.Let(82, Bit.set(82, 4, i), Sum.code())

def C3(+i: U32) -> Sh.Code:
  Ma.Let(81, Bit.set(81, 3, i), C4(i))

def C2(+i: U32) -> Sh.Code:
  Ma.Let(80, Bit.set(80, 2, i), C3(i))

def C1(+i: U32) -> Sh.Code:
  Ma.Let(79, Bit.set(79, 0, i), C2(i))

def Same() -> Sh.Exp:
  X(Ma.Eq(Ma.Shr(G.V(G.T()), 16), Ma.And(G.M(G.K(G.At.epoch())), G.K(65535))))

def Read.exp(+i: U32) -> Sh.Exp:
  X(G.Board(Ma.Add(G.V(G.CH()), G.K(i)), G.K(0)))

def In(+i: U32) -> Sh.Code:
  Ma.Let(G.T(), Read.exp(i), G.When(Same(), C1(i)))

def There(+i: U32) -> Sh.Exp:
  Ma.Lt(Ma.Add(G.V(G.CH()), G.K(i)), G.V(G.J()))

def Code(+i: U32) -> Sh.Code:
  G.When(There(i), In(i))

def code.is(+i: U32) -> {Code(i) == G.Group.slice(G.Board.see(i)) : Sh.Code}:
  {==}

# The state after it
# ------------------

# the values that x, the word of the lane i, makes of those before it
def News(+x: U32, +w: U32, +i: Nat, +zs: Xs(), +p: U32, +q: U32, +us: L.Sets()) -> L.Sets():
  Con{L.Known{G.U0(), U32.or(q, U32.and(O.Right(x, 1n), 1))}, Con{L.Known{G.T2(), U32.add(p, U32.and(O.Right(x, 5n), 2047))}, Con{L.Known{82, U32.or(C.Col(4n, zs), O.Left(U32.and(O.Right(x, 4n), 1), i))},
    Con{L.Known{81, U32.or(C.Col(3n, zs), O.Left(U32.and(O.Right(x, 3n), 1), i))}, Con{L.Known{80, U32.or(C.Col(2n, zs), O.Left(U32.and(O.Right(x, 2n), 1), i))},
      Con{L.Known{79, U32.or(C.Col(0n, zs), O.Left(U32.and(O.Right(x, 0n), 1), i))}, Con{L.Known{G.T(), w}, us}}}}}}}

def bits.new(+i: Nat, +k: Nat, +ys: Xs(), +x: U32, h: {Gr.Nth(i, ys) == x : U32}) -> {Some{U32.or(C.Col(k, A.First(i, ys)), O.Left(U32.and(O.Right(x, k), 1), i))} == Some{C.Col(k, A.First(1n+i, ys))} : Maybe<&2, U32>}:
  %J.snoc(i, k, ys) : {Some{U32.or(C.Col(k, A.First(i, ys)), O.Left(U32.and(O.Right(x, k), 1), i))} == Some{_} : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.Nth(i, ys), x, h) : {Some{U32.or(C.Col(k, A.First(i, ys)), O.Left(U32.and(O.Right(x, k), 1), i))} == Some{U32.or(C.Col(k, A.First(i, ys)), O.Left(Me.Bit(A.Bit(k, _)), i))} : Maybe<&2, U32>}
  %Wb.one(k, x) : {Some{U32.or(C.Col(k, A.First(i, ys)), O.Left(U32.and(O.Right(x, k), 1), i))} == Some{U32.or(C.Col(k, A.First(i, ys)), O.Left(_, i))} : Maybe<&2, U32>}
  {==}

def pages.new(+n: Nat, +xs: Xs(), +x: U32, h: {Gr.Nth(n, xs) == x : U32}) -> {Some{U32.add(Bt.Pages(A.First(n, xs), 0), U32.and(O.Right(x, 5n), 2047))} == Some{Bt.Pages(A.First(1n+n, xs), 0)} : Maybe<&2, U32>}:
  %J.pages.snoc(n, xs, 0) : {Some{U32.add(Bt.Pages(A.First(n, xs), 0), U32.and(O.Right(x, 5n), 2047))} == Some{_} : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.Nth(n, xs), x, h) : {Some{U32.add(Bt.Pages(A.First(n, xs), 0), U32.and(O.Right(x, 5n), 2047))} == Some{U32.add(Bt.Pages(A.First(n, xs), 0), U32.and(U32.shrn(_, 5n), 2047))} : Maybe<&2, U32>}
  %Wb.right(5n, x) : {Some{U32.add(Bt.Pages(A.First(n, xs), 0), U32.and(O.Right(x, 5n), 2047))} == Some{U32.add(Bt.Pages(A.First(n, xs), 0), U32.and(_, 2047))} : Maybe<&2, U32>}
  {==}

def full.new(+n: Nat, +xs: Xs(), +x: U32, h: {Gr.Nth(n, xs) == x : U32}) -> {Some{U32.or(Bt.Full(A.First(n, xs), 0), U32.and(O.Right(x, 1n), 1))} == Some{Bt.Full(A.First(1n+n, xs), 0)} : Maybe<&2, U32>}:
  %J.full.snoc(n, xs, 0) : {Some{U32.or(Bt.Full(A.First(n, xs), 0), U32.and(O.Right(x, 1n), 1))} == Some{_} : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.Nth(n, xs), x, h) : {Some{U32.or(Bt.Full(A.First(n, xs), 0), U32.and(O.Right(x, 1n), 1))} == Some{U32.or(Bt.Full(A.First(n, xs), 0), U32.and(U32.shrn(_, 1n), 1))} : Maybe<&2, U32>}
  %Wb.right(1n, x) : {Some{U32.or(Bt.Full(A.First(n, xs), 0), U32.and(O.Right(x, 1n), 1))} == Some{U32.or(Bt.Full(A.First(n, xs), 0), U32.and(_, 1))} : Maybe<&2, U32>}
  {==}

# known values over the ones before
def at.over(+us: L.Sets(), +vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)),
    a: {L.Look(us, vs, 79) == Some{C.Col(0n, A.First(i, Bt.After(ch, xs)))} : Maybe<&2, U32>}, c: {L.Look(us, vs, 80) == Some{C.Col(2n, A.First(i, Bt.After(ch, xs)))} : Maybe<&2, U32>}, d: {L.Look(us, vs, 81) == Some{C.Col(3n, A.First(i, Bt.After(ch, xs)))} : Maybe<&2, U32>},
    e: {L.Look(us, vs, 82) == Some{C.Col(4n, A.First(i, Bt.After(ch, xs)))} : Maybe<&2, U32>}, p: {L.Look(us, vs, G.T2()) == Some{Bt.Pages(A.First(Nat.add(ch, i), xs), 0)} : Maybe<&2, U32>}, q: {L.Look(us, vs, G.U0()) == Some{Bt.Full(A.First(Nat.add(ch, i), xs), 0)} : Maybe<&2, U32>},
    m: {L.Look(us, vs, G.CH()) == Some{Gr.U(ch)} : Maybe<&2, U32>}, n: {L.Look(us, vs, G.J()) == Some{Gr.U(List.length(&2, U32, xs))} : Maybe<&2, U32>}, o: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>},
    s: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}, t: {L.Look(us, vs, Ma.Two()) == Some{Gr.U(two)} : Maybe<&2, U32>}, u: {L.Look(us, vs, G.Bank()) == Some{Me.Bit(b)} : Maybe<&2, U32>}) -> At(L.Puts(us, vs), l, two, b, xs, ch, i):
  +zs = A.First(i, Bt.After(ch, xs))
  (L.room.puts(us, vs, r), (L.knows(us, vs, 79, C.Col(0n, zs), r, g, a), (L.knows(us, vs, 80, C.Col(2n, zs), r, g, c), (L.knows(us, vs, 81, C.Col(3n, zs), r, g, d), (L.knows(us, vs, 82, C.Col(4n, zs), r, g, e),
    (L.knows(us, vs, G.T2(), Bt.Pages(A.First(Nat.add(ch, i), xs), 0), r, g, p), (L.knows(us, vs, G.U0(), Bt.Full(A.First(Nat.add(ch, i), xs), 0), r, g, q), (L.knows(us, vs, G.CH(), Gr.U(ch), r, g, m),
      (L.knows(us, vs, G.J(), Gr.U(List.length(&2, U32, xs)), r, g, n), (L.knows(us, vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))), r, g, o), (L.knows(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), r, g, s), (L.knows(us, vs, Ma.Two(), Gr.U(two), r, g, t),
        (L.knows(us, vs, G.Bank(), Me.Bit(b), r, g, u), Unit{})))))))))))))

# the lane i counts
def at.new(+vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +w: U32, +r: L.Room(vs), +h: {Gr.Nth(Nat.add(ch, i), xs) == w : U32}) ->
    At(L.Puts(News(w, w, i, A.First(i, Bt.After(ch, xs)), Bt.Pages(A.First(Nat.add(ch, i), xs), 0), Bt.Full(A.First(Nat.add(ch, i), xs), 0), Known(l, two, b, xs, ch, i)), vs), l, two, b, xs, ch, 1n+i):
  +ys = Bt.After(ch, xs)
  +n = Nat.add(ch, i)
  +us = News(w, w, i, A.First(i, ys), Bt.Pages(A.First(n, xs), 0), Bt.Full(A.First(n, xs), 0), Known(l, two, b, xs, ch, i))
  +z = {Equal.trans(U32, Gr.Nth(i, ys), Gr.Nth(n, xs), w, S.nth.after(ch, i, xs), h) : {Gr.Nth(i, ys) == w : U32}}
  +e = K.add.succ(ch, i)
  at.over(us, vs, l, two, b, xs, ch, 1n+i, r, {==}, bits.new(i, 0n, ys, w, z), bits.new(i, 2n, ys, w, z), bits.new(i, 3n, ys, w, z), bits.new(i, 4n, ys, w, z),
    (%Equal.sym(Nat, Nat.add(ch, 1n+i), 1n+n, e) : {L.Look(us, vs, G.T2()) == Some{Bt.Pages(A.First(_, xs), 0)} : Maybe<&2, U32>}; pages.new(n, xs, w, h)), (%Equal.sym(Nat, Nat.add(ch, 1n+i), 1n+n, e) : {L.Look(us, vs, G.U0()) == Some{Bt.Full(A.First(_, xs), 0)} : Maybe<&2, U32>}; full.new(n, xs, w, h)),
    {==}, {==}, {==}, {==}, {==}, {==})

def same.some(+x: U32, +y: U32, h: {x == y : U32}) -> {Some{x} == Some{y} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, y, h)

def has.same(+vs: Xs(), +i: U32, +x: U32, +y: U32, h: {x == y : U32}, a: Bt.Vars.has(vs, i, x)) -> Bt.Vars.has(vs, i, y):
  %h : Bt.Vars.has(vs, i, _)
  a

# the lane i does not count: the same values say it of one lane more
def at.none(+vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +h: {Gr.Nth(Nat.add(ch, i), xs) == 0 : U32}, a: At(vs, l, two, b, xs, ch, i)) -> At(vs, l, two, b, xs, ch, 1n+i):
  match a:
    case (r, (a1, (a2, (a3, (a4, (p, (q, rest))))))):
      +ys = Bt.After(ch, xs)
      +n = Nat.add(ch, i)
      +zs = A.First(i, ys)
      +us = A.First(1n+i, ys)
      +z = {Equal.trans(U32, Gr.Nth(i, ys), Gr.Nth(n, xs), 0, S.nth.after(ch, i, xs), h) : {Gr.Nth(i, ys) == 0 : U32}}
      +e = K.add.succ(ch, i)
      (r, (has.same(vs, 79, C.Col(0n, zs), C.Col(0n, us), J.snoc.none(i, 0n, ys, z), a1), (has.same(vs, 80, C.Col(2n, zs), C.Col(2n, us), J.snoc.none(i, 2n, ys, z), a2), (has.same(vs, 81, C.Col(3n, zs), C.Col(3n, us), J.snoc.none(i, 3n, ys, z), a3),
        (has.same(vs, 82, C.Col(4n, zs), C.Col(4n, us), J.snoc.none(i, 4n, ys, z), a4),
          ((%Equal.sym(Nat, Nat.add(ch, 1n+i), 1n+n, e) : Bt.Vars.has(vs, G.T2(), Bt.Pages(A.First(_, xs), 0)); has.same(vs, G.T2(), Bt.Pages(A.First(n, xs), 0), Bt.Pages(A.First(1n+n, xs), 0), J.pages.none(n, xs, 0, h), p)),
            ((%Equal.sym(Nat, Nat.add(ch, 1n+i), 1n+n, e) : Bt.Vars.has(vs, G.U0(), Bt.Full(A.First(_, xs), 0)); has.same(vs, G.U0(), Bt.Full(A.First(n, xs), 0), Bt.Full(A.First(1n+n, xs), 0), J.full.none(n, xs, 0, h), q)), rest)))))))

# The run
# -------

def Seen(+kp: L.Sets(), +c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & At(ws, l, two, b, xs, ch, 1n+i) & L.Has.all(kp, ws) & Bt.Vars.but(See.vars(), vs, ws)>

# one bit in its place
def bit.put(+w: U32, +v: U32, +k: Nat, +i: Nat, h: Li.Le(i, 16n)) -> {Maybe.bind(&2, U32, U32, Me.Bin.eval(Sh.Bin.shl{}, U32.and(O.Right(w, k), 1), Gr.U(i)), b => Some{U32.or(v, b)}) == Some{U32.or(v, O.Left(U32.and(O.Right(w, k), 1), i))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, U32.and(O.Right(w, k), 1), Gr.U(i)), Some{O.Left(U32.and(O.Right(w, k), 1), i)}, J.shl.by(i, U32.and(O.Right(w, k), 1), h)) :
    {Maybe.bind(&2, U32, U32, _, b => Some{U32.or(v, b)}) == Some{U32.or(v, O.Left(U32.and(O.Right(w, k), 1), i))} : Maybe<&2, U32>}
  {==}

# the sets, over any known values with those before
def sets(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +w: U32, +r: L.Room(vs), +h: Li.Le(i, 16n)) ->
    {Me.Code.run(C1(Gr.U(i)), n, 0, 0, L.Puts(Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs), bs) ==
      Some{Me.St{L.Puts(News(w, w, i, A.First(i, Bt.After(ch, xs)), Bt.Pages(A.First(Nat.add(ch, i), xs), 0), Bt.Full(A.First(Nat.add(ch, i), xs), 0), Known(l, two, b, xs, ch, i)), vs), bs}} : Maybe<&2, Me.St>}:
  +zs = A.First(i, Bt.After(ch, xs))
  +p = Bt.Pages(A.First(Nat.add(ch, i), xs), 0)
  +q = Bt.Full(A.First(Nat.add(ch, i), xs), 0)
  +j = Gr.U(i)
  +u0 : L.Sets() = Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}
  +u1 : L.Sets() = Con{L.Known{79, U32.or(C.Col(0n, zs), O.Left(U32.and(O.Right(w, 0n), 1), i))}, u0}
  +u2 : L.Sets() = Con{L.Known{80, U32.or(C.Col(2n, zs), O.Left(U32.and(O.Right(w, 2n), 1), i))}, u1}
  +u3 : L.Sets() = Con{L.Known{81, U32.or(C.Col(3n, zs), O.Left(U32.and(O.Right(w, 3n), 1), i))}, u2}
  +u4 : L.Sets() = Con{L.Known{82, U32.or(C.Col(4n, zs), O.Left(U32.and(O.Right(w, 4n), 1), i))}, u3}
  +end = {Some{Me.St{L.Puts(News(w, w, i, zs, p, q, Known(l, two, b, xs, ch, i)), vs), bs}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C1(j), n, 0, 0, L.Puts(u0, vs), bs), Me.Code.run(C2(j), n, 0, 0, L.Puts(u1, vs), bs), end, L.set(79, Bit.set(79, 0, j), C2(j), n, u0, vs, bs, U32.or(C.Col(0n, zs), O.Left(U32.and(O.Right(w, 0n), 1), i)), r, {==}, bit.put(w, C.Col(0n, zs), 0n, i, h)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C2(j), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(C3(j), n, 0, 0, L.Puts(u2, vs), bs), end, L.set(80, Bit.set(80, 2, j), C3(j), n, u1, vs, bs, U32.or(C.Col(2n, zs), O.Left(U32.and(O.Right(w, 2n), 1), i)), r, {==}, bit.put(w, C.Col(2n, zs), 2n, i, h)),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C3(j), n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(C4(j), n, 0, 0, L.Puts(u3, vs), bs), end, L.set(81, Bit.set(81, 3, j), C4(j), n, u2, vs, bs, U32.or(C.Col(3n, zs), O.Left(U32.and(O.Right(w, 3n), 1), i)), r, {==}, bit.put(w, C.Col(3n, zs), 3n, i, h)),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(C4(j), n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(Sum.code(), n, 0, 0, L.Puts(u4, vs), bs), end, L.set(82, Bit.set(82, 4, j), Sum.code(), n, u3, vs, bs, U32.or(C.Col(4n, zs), O.Left(U32.and(O.Right(w, 4n), 1), i)), r, {==}, bit.put(w, C.Col(4n, zs), 4n, i, h)),
          L.row(Sum.code(), n, u4, vs, bs, News(w, w, i, zs, p, q, Known(l, two, b, xs, ch, i)), r, {==}, {==}, {==})))))

# whether the board is of this epoch
def Same.of(+w: U32, m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, a => Some{U32.and(a, 65535)}), b => Some{Me.Bit(U32.is_eq(O.Right(w, 16n), b))})

def Epoch.word(+bs: Mm.Buffers, +l: Nat, +two: Nat) -> Maybe<&2, U32>:
  Me.Read(bs, 0, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), 47)))

def Now(+w: U32, +e: U32) -> Bool:
  U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535))

def same.is(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +w: U32) -> {L.Ev(Same(), n, Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs, bs) == Same.of(w, Epoch.word(bs, l, two)) : Maybe<&2, U32>}:
  {==}

def same(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +w: U32, +e: U32, +h: {Epoch.word(bs, l, two) == Some{e} : Maybe<&2, U32>}) ->
    {L.Ev(Same(), n, Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs, bs) == Some{Me.Bit(Now(w, e))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, L.Ev(Same(), n, Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs, bs), Same.of(w, Epoch.word(bs, l, two)), same.is(n, vs, bs, l, two, b, xs, ch, i, w)) : {_ == Some{Me.Bit(Now(w, e))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Epoch.word(bs, l, two), Some{e}, h) : {Same.of(w, _) == Some{Me.Bit(Now(w, e))} : Maybe<&2, U32>}
  %Wb.right(16n, w) : {Same.of(w, Some{e}) == Some{Me.Bit(U32.is_eq(_, U32.and(e, 65535)))} : Maybe<&2, U32>}
  {==}

def at.word(+vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +w: U32, +r: L.Room(vs)) -> At(L.Puts(Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs), l, two, b, xs, ch, i):
  at.over(Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs, l, two, b, xs, ch, i, r, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# after the word is there
def epoch.if(q: Bool, +kp: L.Sets(), +no: L.Sets.not(kp, See.vars()), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +vs: Xs(), +hk: L.Has.all(kp, vs), +bs: Mm.Buffers, +w: U32, +e: U32, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b, xs, ch, i), vs), +h: Li.Le(i, 16n), +qe: {Now(w, e) == q : Bool},
    +nw: {Gr.Nth(Nat.add(ch, i), xs) == Bt.Counted(w, e) : U32}, +run: {Me.Code.run(Code(Gr.U(i)), Gr.U(l), 0, 0, vs, bs) == L.Branch(q, C1(Gr.U(i)), Ma.End(), Gr.U(l), L.Puts(Con{L.Known{G.T(), w}, Known(l, two, b, xs, ch, i)}, vs), bs) : Maybe<&2, Me.St>}) ->
    Seen(kp, Code(Gr.U(i)), l, two, b, xs, ch, i, vs, bs):
  match q:
    case True{}:
      +n = Nat.add(ch, i)
      +zs = A.First(i, Bt.After(ch, xs))
      +p = Bt.Pages(A.First(n, xs), 0)
      +f = Bt.Full(A.First(n, xs), 0)
      +kk = Known(l, two, b, xs, ch, i)
      +us = News(w, w, i, zs, p, f, kk)
      +x = {Equal.trans(U32, Gr.Nth(n, xs), Bt.Counted(w, e), w, nw, (%Equal.sym(Bool, Now(w, e), True{}, qe) : {Bool.pick(U32, _, w, 0) == w : U32}; {==})) : {Gr.Nth(n, xs) == w : U32}}
      (L.Puts(us, vs), (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(Gr.U(i)), Gr.U(l), 0, 0, vs, bs), Me.Code.run(C1(Gr.U(i)), Gr.U(l), 0, 0, L.Puts(Con{L.Known{G.T(), w}, kk}, vs), bs), Some{Me.St{L.Puts(us, vs), bs}}, run, sets(Gr.U(l), vs, bs, l, two, b, xs, ch, i, w, r, h)),
        (at.new(vs, l, two, b, xs, ch, i, w, r, x), (L.keep.known(kp, News(w, w, i, zs, p, f, Nil{}), kk, See.vars(), vs, r, kn, {==}, {==}, hk, no), L.but.known(News(w, w, i, zs, p, f, Nil{}), kk, See.vars(), vs, r, kn, {==}, {==})))))
    case False{}:
      +n = Nat.add(ch, i)
      +kk = Known(l, two, b, xs, ch, i)
      +us : L.Sets() = Con{L.Known{G.T(), w}, kk}
      +x = {Equal.trans(U32, Gr.Nth(n, xs), Bt.Counted(w, e), 0, nw, (%Equal.sym(Bool, Now(w, e), False{}, qe) : {Bool.pick(U32, _, w, 0) == 0 : U32}; {==})) : {Gr.Nth(n, xs) == 0 : U32}}
      (L.Puts(us, vs), (run, (at.none(L.Puts(us, vs), l, two, b, xs, ch, i, x, at.word(vs, l, two, b, xs, ch, i, w, r)), (L.keep.known(kp, [L.Known{G.T(), w}], kk, See.vars(), vs, r, kn, {==}, {==}, hk, no), L.but.known([L.Known{G.T(), w}], kk, See.vars(), vs, r, kn, {==}, {==})))))

def add.small(+ch: Nat, +i: Nat) -> {U32.add(Gr.U(ch), Gr.U(i)) == Gr.U(Nat.add(ch, i)) : U32}:
  Equal.sym(U32, Gr.U(Nat.add(ch, i)), U32.add(Gr.U(ch), Gr.U(i)), Gr.nat(ch, i))

def there.word(+kp: L.Sets(), +no: L.Sets.not(kp, See.vars()), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +vs: Xs(), +hk: L.Has.all(kp, vs), +bs: Mm.Buffers, +e: U32, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b, xs, ch, i), vs), +h: Li.Le(i, 16n), +sn: S.Small(Nat.add(ch, i)),
    +ep: Bt.Slot.is(bs, two, l, 47n, e), +run: {Me.Code.run(Code(Gr.U(i)), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(In(Gr.U(i)), Gr.U(l), 0, 0, L.Puts(Known(l, two, b, xs, ch, i), vs), bs) : Maybe<&2, Me.St>},
    s: Sw.Word.at(xs, 0n, Nat.add(ch, i), bs, two, b, e)) -> Seen(kp, Code(Gr.U(i)), l, two, b, xs, ch, i, vs, bs):
  match s:
    case (+w, (+sl, +nw)):
      +n = Gr.U(l)
      +kk = Known(l, two, b, xs, ch, i)
      +us : L.Sets() = Con{L.Known{G.T(), w}, kk}
      +base = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
      +q = Now(w, e)
      +d = G.When(Same(), C1(Gr.U(i)))
      +re = {P.read.at(bs, U32.add(base, U32.add(Gr.U(Sl.Slice.links(two)), 47)), P.At(l, two, 47n), e, P.own(l, two, 47n), ep) : {Epoch.word(bs, l, two) == Some{e} : Maybe<&2, U32>}}
      +rd = {(%Equal.sym(U32, U32.add(Gr.U(ch), Gr.U(i)), Gr.U(Nat.add(ch, i)), add.small(ch, i)) : {Me.Read(bs, 0, P.Board(base, _, two, b, 0)) == Some{w} : Maybe<&2, U32>};
        P.read.at(bs, P.Board(base, Gr.U(Nat.add(ch, i)), two, b, 0), P.At(Nat.add(ch, i), two, Bt.Place(b, 0n)), w, P.board(base, Nat.add(ch, i), two, b, 0n, sn), sl)) : {Me.Read(bs, 0, P.Board(base, U32.add(Gr.U(ch), Gr.U(i)), two, b, 0)) == Some{w} : Maybe<&2, U32>}}
      epoch.if(q, kp, no, l, two, b, xs, ch, i, vs, hk, bs, w, e, r, kn, h, {==}, nw,
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(Gr.U(i)), n, 0, 0, vs, bs), Me.Code.run(In(Gr.U(i)), n, 0, 0, L.Puts(kk, vs), bs), L.Branch(q, C1(Gr.U(i)), Ma.End(), n, L.Puts(us, vs), bs), run,
          Equal.trans(Maybe<&2, Me.St>, Me.Code.run(In(Gr.U(i)), n, 0, 0, L.Puts(kk, vs), bs), Me.Code.run(d, n, 0, 0, L.Puts(us, vs), bs), L.Branch(q, C1(Gr.U(i)), Ma.End(), n, L.Puts(us, vs), bs),
            L.set(G.T(), Read.exp(Gr.U(i)), d, n, kk, vs, bs, w, r, {==}, rd), L.if(Same(), C1(Gr.U(i)), Ma.End(), n, us, vs, bs, Me.Bit(q), q, r, {==}, same(n, vs, bs, l, two, b, xs, ch, i, w, e, re), L.bit.ne(q)))))

def there.if(q: Bool, +kp: L.Sets(), +no: L.Sets.not(kp, See.vars()), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +vs: Xs(), +hk: L.Has.all(kp, vs), +bs: Mm.Buffers, +e: U32, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b, xs, ch, i), vs), +h: Li.Le(i, 16n), +sn: S.Small(Nat.add(ch, i)), +ep: Bt.Slot.is(bs, two, l, 47n, e),
    sh: Bt.Shown(xs, 0n, bs, two, b, e), +qe: {Nat.is_lt(Nat.add(ch, i), List.length(&2, U32, xs)) == q : Bool},
    +run: {Me.Code.run(Code(Gr.U(i)), Gr.U(l), 0, 0, L.Puts(Known(l, two, b, xs, ch, i), vs), bs) == L.Branch(q, In(Gr.U(i)), Ma.End(), Gr.U(l), L.Puts(Known(l, two, b, xs, ch, i), vs), bs) : Maybe<&2, Me.St>}) -> Seen(kp, Code(Gr.U(i)), l, two, b, xs, ch, i, vs, bs):
  match q:
    case True{}:
      +kk = Known(l, two, b, xs, ch, i)
      there.word(kp, no, l, two, b, xs, ch, i, vs, hk, bs, e, r, kn, h, sn, ep, (%L.selfs(kk, vs, kn) : {Me.Code.run(Code(Gr.U(i)), Gr.U(l), 0, 0, _, bs) == Me.Code.run(In(Gr.U(i)), Gr.U(l), 0, 0, L.Puts(kk, vs), bs) : Maybe<&2, Me.St>}; run),
        Sw.word.at(Nat.add(ch, i), xs, 0n, bs, two, b, e, sh, K.lt.le(Nat.add(ch, i), List.length(&2, U32, xs), qe)))
    case False{}:
      +kk = Known(l, two, b, xs, ch, i)
      (vs, ((%L.selfs(kk, vs, kn) : {Me.Code.run(Code(Gr.U(i)), Gr.U(l), 0, 0, _, bs) == Some{Me.St{_, bs}} : Maybe<&2, Me.St>}; run),
        (at.none(vs, l, two, b, xs, ch, i, J.nth.out(Nat.add(ch, i), xs, K.lt.not(Nat.add(ch, i), List.length(&2, U32, xs), qe)), (r, kn)), (hk, L.but.same(See.vars(), vs)))))

def see(+kp: L.Sets(), +no: L.Sets.not(kp, See.vars()), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +ch: Nat, +i: Nat, +vs: Xs(), +hk: L.Has.all(kp, vs), +bs: Mm.Buffers, +e: U32, +h: Li.Le(i, 16n), +sn: S.Small(Nat.add(ch, i)), +sx: S.Small(List.length(&2, U32, xs)), +ep: Bt.Slot.is(bs, two, l, 47n, e),
    sh: Bt.Shown(xs, 0n, bs, two, b, e), a: At(vs, l, two, b, xs, ch, i)) -> Seen(kp, Code(Gr.U(i)), l, two, b, xs, ch, i, vs, bs):
  match a:
    case (+r, +kn):
      +n = Nat.add(ch, i)
      +m = List.length(&2, U32, xs)
      +q = Nat.is_lt(n, m)
      there.if(q, kp, no, l, two, b, xs, ch, i, vs, hk, bs, e, r, kn, h, sn, ep, sh, {==},
        L.if(There(Gr.U(i)), In(Gr.U(i)), Ma.End(), Gr.U(l), Known(l, two, b, xs, ch, i), vs, bs, Me.Bit(q), q, r, {==},
          (%Equal.sym(U32, U32.add(Gr.U(ch), Gr.U(i)), Gr.U(n), add.small(ch, i)) : {Some{Me.Bit(U32.is_lt(_, Gr.U(m)))} == Some{Me.Bit(q)} : Maybe<&2, U32>}; Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_lt(Gr.U(n), Gr.U(m)), q, F.lt.small(n, m, sn, sx))), L.bit.ne(q)))
