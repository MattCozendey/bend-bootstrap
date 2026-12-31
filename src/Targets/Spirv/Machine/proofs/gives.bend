import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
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
import ./finds.bend as Fs
import ./questions.bend as Q
import ./places.bend as P
import ./words_board.bend as Wb
import ./marks.bend as M

# A lane gives the offers that others take
# ========================================

def Xs() -> Data:
  List<&2, U32>

# The word of its own board
# -------------------------

def Word.at(+xs: Xs(), +m: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32) -> Type:
  Sigma<U32, w => Bt.Slot.is(bs, two, Nat.add(m, i), Bt.Place(b, 0n), w) & {Gr.Nth(i, xs) == Bt.Counted(w, e) : U32}>

def word.next(+xs: Xs(), +x: U32, +m: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Word.at(xs, 1n+m, i, bs, two, b, e)) -> Word.at(Con{x, xs}, m, 1n+i, bs, two, b, e):
  match h:
    case (+w, (s, c)):
      (w, ((%Equal.sym(Nat, Nat.add(m, 1n+i), 1n+Nat.add(m, i), K.add.succ(m, i)) : Bt.Slot.is(bs, two, _, Bt.Place(b, 0n), w); s), c))

def word.at(i: Nat, xs: Xs(), +m: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Bt.Shown(xs, m, bs, two, b, e), g: Li.Le(1n+i, List.length(&2, U32, xs))) -> Word.at(xs, m, i, bs, two, b, e):
  match i xs h:
    case +i Nil{} _:
      K.ff(Word.at(Nil{}, m, i, bs, two, b, e), g)
    case 0n Con{+x, +rest} Tuple{(+w, (s, c)), _}:
      (w, ((%Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)) : Bt.Slot.is(bs, two, _, Bt.Place(b, 0n), w); s), c))
    case 1n+(+i) Con{+x, +rest} Tuple{_, more}:
      word.next(rest, x, m, i, bs, two, b, e, word.at(i, rest, 1n+m, bs, two, b, e, more, g))

# What the lane knows
# -------------------

def Kn(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat) -> L.Sets():
  Con{L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, Con{L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Con{L.Known{Ma.Two(), Gr.U(two)}, Con{L.Known{G.Bank(), Me.Bit(b)},
    Con{L.Known{G.J(), Gr.U(List.length(&2, U32, xs))}, Con{L.Known{G.Fc(), Gr.U(f)}, Q.Known(l, xs)}}}}}}

def lanes(+vs: Xs(), +xs: Xs(), b: Bt.Board.read(vs, xs)) -> Bt.Vars.has(vs, G.J(), Gr.U(List.length(&2, U32, xs))):
  match b:
    case (j, _):
      j

def known(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, k: Bt.Knows(vs, bs, two, l, b, e), +bo: Bt.Board.read(vs, xs), fc: Bt.Vars.has(vs, G.Fc(), Gr.U(f))) -> L.Has.all(Kn(l, two, b, xs, f), vs):
  match k:
    case (_, (me, (ba, (re, (tw, (bk, _)))))):
      (ba, (re, (tw, (bk, (lanes(vs, xs, bo), (fc, Q.known(vs, l, xs, bo, me)))))))

def epoch(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e)) -> Bt.Slot.is(bs, two, l, 47n, e):
  match k:
    case (_, (_, (_, (_, (_, (_, s)))))):
      s

# The code in parts
# -----------------

def E0() -> Sh.Exp:
  M.X(Ma.And(Ma.Shr(G.Board(G.V(G.Me()), G.K(0)), 2), G.K(7)))

def T0() -> Sh.Exp:
  M.X(Ma.And(Ma.Ne(G.V(G.T2()), G.K(0)), Ma.Eq(Ma.Shr(G.Board(G.V(G.Me()), G.K(0)), 16), Ma.And(G.M(G.K(G.At.epoch())), G.K(65535)))))

def T1() -> Sh.Exp:
  Ma.Lt(G.V(G.Me()), G.V(G.J()))

def E3() -> Sh.Exp:
  Ma.Or0(Ma.Lt(G.V(G.KL()), G.V(G.KH())), Ma.Sub(G.V(G.KH()), G.V(G.KL())))

def E4() -> Sh.Exp:
  G.Pick(Ma.Lt(G.V(G.KL()), G.V(G.T2())), G.V(G.KL()), G.V(G.T2()))

def In3() -> Sh.Code:
  Ma.Let(G.KL(), E4(), M.Four())

def In2() -> Sh.Code:
  Ma.Let(G.KL(), E3(), In3())

def In1() -> Sh.Code:
  Ma.Let(G.KH(), G.Bits.count(G.V(G.FL()), G.V(G.FH())), In2())

def In() -> Sh.Code:
  Ma.Let(G.KL(), G.Offers.before(), In1())

def Rest.code() -> Sh.Code:
  G.When(T0(), G.When(T1(), In()))

# the code of G.Given on a slice
def Code() -> Sh.Code:
  Ma.Let(G.T2(), E0(), Rest.code())

def code.is() -> {Code() == G.Group.slice(G.Given()) : Sh.Code}:
  {==}

# The two questions
# -----------------

def V0(r: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, r, a => Some{O.Right(a, 2n)}), a => Some{U32.and(a, 7)})

def V1(r: Maybe<&2, U32>, +s: Maybe<&2, U32>, +c: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, r, a => Some{O.Right(a, 16n)}), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, s, a => Some{U32.and(a, 65535)}), b => Some{Me.Bit(U32.is_eq(a, b))})), b => Some{U32.and(Me.Bit(U32.is_ne(c, 0)), b)})

def Own.word(+bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool) -> Maybe<&2, U32>:
  Me.Read(bs, 0, P.Board(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), two, b, 0))

def Epoch.word(+bs: Mm.Buffers, +l: Nat, +two: Nat) -> Maybe<&2, U32>:
  Me.Read(bs, 0, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), 47)))

def e0.is(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat) -> {L.Ev(E0(), n, Kn(l, two, b, xs, f), vs, bs) == V0(Own.word(bs, l, two, b)) : Maybe<&2, U32>}:
  {==}

def Us1(+c: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat) -> L.Sets():
  Con{L.Known{G.T2(), Gr.U(c)}, Kn(l, two, b, xs, f)}

def t0.is(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +c: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat) -> {L.Ev(T0(), n, Us1(c, l, two, b, xs, f), vs, bs) == V1(Own.word(bs, l, two, b), Epoch.word(bs, l, two), Gr.U(c)) : Maybe<&2, U32>}:
  {==}

def and.bits(p: Bool, q: Bool) -> {U32.and(Me.Bit(p), Me.Bit(q)) == Me.Bit(p && q) : U32}:
  match p q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# whether the lane has offers, and its board is of this epoch
def Has(+c: Nat, +w: U32, +e: U32) -> Bool:
  U32.is_ne(Gr.U(c), 0) && U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535))

def t0(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +c: Nat, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +w: U32, +e: U32, +h: {Own.word(bs, l, two, b) == Some{w} : Maybe<&2, U32>}, +k: {Epoch.word(bs, l, two) == Some{e} : Maybe<&2, U32>}) ->
    {L.Ev(T0(), n, Us1(c, l, two, b, xs, f), vs, bs) == Some{Me.Bit(Has(c, w, e))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, L.Ev(T0(), n, Us1(c, l, two, b, xs, f), vs, bs), V1(Own.word(bs, l, two, b), Epoch.word(bs, l, two), Gr.U(c)), t0.is(n, vs, bs, c, l, two, b, xs, f)) : {_ == Some{Me.Bit(Has(c, w, e))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Own.word(bs, l, two, b), Some{w}, h) : {V1(_, Epoch.word(bs, l, two), Gr.U(c)) == Some{Me.Bit(Has(c, w, e))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Epoch.word(bs, l, two), Some{e}, k) : {V1(Some{w}, _, Gr.U(c)) == Some{Me.Bit(Has(c, w, e))} : Maybe<&2, U32>}
  %Wb.right(16n, w) : {Some{U32.and(Me.Bit(U32.is_ne(Gr.U(c), 0)), Me.Bit(U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))))} == Some{Me.Bit(U32.is_ne(Gr.U(c), 0) && U32.is_eq(_, U32.and(e, 65535)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(Me.Bit(U32.is_ne(Gr.U(c), 0)), Me.Bit(U32.is_eq(O.Right(w, 16n), U32.and(e, 65535)))), Me.Bit(U32.is_ne(Gr.U(c), 0) && U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))),
    and.bits(U32.is_ne(Gr.U(c), 0), U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))))

# What follows when the answer is no, or yes
# ------------------------------------------

def nz.no(+p: Nat, +h: S.Small(1n+p), e: {U32.is_ne(Gr.U(1n+p), 0) == False{} : Bool}) -> {1n+p == 0n : Nat}:
  K.ft({1n+p == 0n : Nat}, Equal.trans(Bool, True{}, U32.is_ne(Gr.U(1n+p), 0), False{}, Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), GT{}, U32.cmp(Gr.U(1n+p), Gr.U(0n)), Equal.sym(Cmp, U32.cmp(Gr.U(1n+p), Gr.U(0n)), GT{}, F.cmp.small(1n+p, 0n, h, {==}))), e))

def nz(c: Nat, h: S.Small(c), e: {U32.is_ne(Gr.U(c), 0) == False{} : Bool}) -> {c == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      nz.no(p, h, e)

def open.no(q: Bool, +w: U32, +s: S.Small(A.Open(w)), h: {U32.is_ne(Gr.U(A.Open(w)), 0) && q == False{} : Bool}) -> {A.Open(Bool.pick(U32, q, w, 0)) == 0n : Nat}:
  match q:
    case False{}:
      {==}
    case True{}:
      nz(A.Open(w), s, (%K.and.t(U32.is_ne(Gr.U(A.Open(w)), 0)) : {_ == False{} : Bool}; h))

def counted.yes(q: Bool, +w: U32, h: {q == True{} : Bool}) -> {Bool.pick(U32, q, w, 0) == w : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.ff({0 == w : U32}, h)

def open.small(+w: U32) -> S.Small(A.Open(w)):
  K.le.trans(A.Open(w), 7n, 448n, S.open.le(w), {==})

def Out(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +f: Nat, +g: Nat) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, g))) & Bt.Vars.but(Bt.Give.vars(), vs, ws)>

# up to the first question
def start(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +kn: L.Has.all(Kn(l, two, b, xs, f), vs), +h: {Own.word(bs, l, two, b) == Some{w} : Maybe<&2, U32>}) ->
    {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Rest.code(), Gr.U(l), 0, 0, L.Puts(Us1(A.Open(w), l, two, b, xs, f), vs), bs) : Maybe<&2, Me.St>}:
  +us = Kn(l, two, b, xs, f)
  +end = Me.Code.run(Rest.code(), Gr.U(l), 0, 0, L.Puts(Us1(A.Open(w), l, two, b, xs, f), vs), bs)
  %L.selfs(us, vs, kn) : {Me.Code.run(Code(), Gr.U(l), 0, 0, _, bs) == end : Maybe<&2, Me.St>}
  L.set(G.T2(), E0(), Rest.code(), Gr.U(l), us, vs, bs, Gr.U(A.Open(w)), r, {==},
    (%Equal.sym(Maybe<&2, U32>, L.Ev(E0(), Gr.U(l), us, vs, bs), V0(Own.word(bs, l, two, b)), e0.is(Gr.U(l), vs, bs, l, two, b, xs, f)) : {_ == Some{Gr.U(A.Open(w))} : Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Own.word(bs, l, two, b), Some{w}, h) : {V0(_) == Some{Gr.U(A.Open(w))} : Maybe<&2, U32>};
     Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.and(O.Right(w, 2n), 7), Gr.U(A.Open(w)), Wb.open(w))))

# the numbers
def Us5(+g: Nat, +d: Nat, +fr: Nat, +o: Nat, +us: L.Sets()) -> L.Sets():
  Con{L.Known{G.KL(), Gr.U(g)}, Con{L.Known{G.KL(), Gr.U(d)}, Con{L.Known{G.KH(), Gr.U(fr)}, Con{L.Known{G.KL(), Gr.U(o)}, us}}}}

def numbers(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +c: Nat, +r: L.Room(vs), +len: Li.Le(List.length(&2, U32, xs), 64n), +l64: Li.Le(1n+l, 64n), +sc: S.Small(c),
    +an: Q.Is(G.Offers.before(), l, vs, bs, xs, Gr.U(A.Opens(A.First(l, xs))))) ->
    {Me.Code.run(In(), Gr.U(l), 0, 0, L.Puts(Us1(c, l, two, b, xs, f), vs), bs) ==
      Me.Code.run(M.Four(), Gr.U(l), 0, 0, L.Puts(Us5(Nat.min(c, Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs)))), Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs))), A.Frees(xs), A.Opens(A.First(l, xs)), Us1(c, l, two, b, xs, f)), vs), bs) : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +o = A.Opens(A.First(l, xs))
  +fr = A.Frees(xs)
  +d = Nat.sub(fr, o)
  +g = Nat.min(c, d)
  +so = S.first.small(l, xs, S.opens.small(xs, len))
  +sf = K.le.trans(fr, List.length(&2, U32, xs), 448n, S.frees.le(xs), K.le.trans(List.length(&2, U32, xs), 64n, 448n, len, {==}))
  +sd = K.le.trans(d, fr, 448n, K.sub.le(fr, o), sf)
  +u1 = Us1(c, l, two, b, xs, f)
  +u2 : L.Sets() = Con{L.Known{G.KL(), Gr.U(o)}, u1}
  +u3 : L.Sets() = Con{L.Known{G.KH(), Gr.U(fr)}, u2}
  +u4 : L.Sets() = Con{L.Known{G.KL(), Gr.U(d)}, u3}
  +end = Me.Code.run(M.Four(), n, 0, 0, L.Puts(Us5(g, d, fr, o, u1), vs), bs)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(In(), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(In1(), n, 0, 0, L.Puts(u2, vs), bs), end, L.set(G.KL(), G.Offers.before(), In1(), n, u1, vs, bs, Gr.U(o), r, {==}, an),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(In1(), n, 0, 0, L.Puts(u2, vs), bs), Me.Code.run(In2(), n, 0, 0, L.Puts(u3, vs), bs), end, L.set(G.KH(), G.Bits.count(G.V(G.FL()), G.V(G.FH())), In2(), n, u2, vs, bs, Gr.U(fr), r, {==}, Q.frees.all(l, vs, bs, xs, len)),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(In2(), n, 0, 0, L.Puts(u3, vs), bs), Me.Code.run(In3(), n, 0, 0, L.Puts(u4, vs), bs), end,
        L.set(G.KL(), E3(), In3(), n, u3, vs, bs, Gr.U(d), r, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Me.Pick(Me.Bit(U32.is_lt(Gr.U(o), Gr.U(fr))), U32.sub(Gr.U(fr), Gr.U(o)), 0), Gr.U(d), Wb.past(o, fr, so, sf))),
        L.set(G.KL(), E4(), M.Four(), n, u4, vs, bs, Gr.U(g), r, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Me.Pick(Me.Bit(U32.is_lt(Gr.U(d), Gr.U(c))), Gr.U(d), Gr.U(c)), Gr.U(g), Wb.least(d, c, sd, sc))))))

def offers.of(+l: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), a: Q.Answers(l, vs, bs, xs)) -> Q.Is(G.Offers.before(), l, vs, bs, xs, Gr.U(A.Opens(A.First(l, xs)))):
  match a:
    case (_, (_, o)):
      o

def last(a: Bool, b: Bool, c: Bool, +d: Bool, h: {Bool.or(a, Bool.or(b, Bool.or(c, d))) == False{} : Bool}) -> {d == False{} : Bool}:
  match a b c:
    case False{} False{} False{}:
      h
    case True{} _ _:
      K.ft({d == False{} : Bool}, h)
    case False{} True{} _:
      K.ft({d == False{} : Bool}, h)
    case False{} False{} True{}:
      K.ft({d == False{} : Bool}, h)

def fc.other(+i: U32, h: {Bt.Numbers.has(Bt.Give.vars(), i) == False{} : Bool}) -> {Bt.Numbers.has([G.Fc()], i) == False{} : Bool}:
  last(U32.is_eq(G.T2(), i), U32.is_eq(G.KL(), i), U32.is_eq(G.KH(), i), Bool.or(U32.is_eq(G.Fc(), i), False{}), h)

def but.more(+us: Xs(), +ws: Xs(), h: Bt.Vars.but([G.Fc()], us, ws)) -> Bt.Vars.but(Bt.Give.vars(), us, ws):
  +i => +g => h(i)(fc.other(i, g))

def yes.all(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +us: Xs(), +run: {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(M.Four(), Gr.U(l), 0, 0, us, bs) : Maybe<&2, Me.St>},
    but: Bt.Vars.but(Bt.Give.vars(), vs, us), a: M.All(l, two, g, f, us, bs, cs)) -> Out(vs, bs, cs, l, f, g):
  match a:
    case (+ws, (go, (fc, +more))):
      (ws, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(M.Four(), Gr.U(l), 0, 0, us, bs), Some{Me.St{ws, cs}}, run, go), (fc, L.but.trans(Bt.Give.vars(), vs, us, ws, but, but.more(us, ws, more)))))

def given.yes(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +kn: L.Has.all(Kn(l, two, b, xs, f), vs),
    +len: Li.Le(List.length(&2, U32, xs), 64n), +inn: Li.Le(1n+l, List.length(&2, U32, xs)), +o4: Li.Le(A.Open(w), 4n), +nw: {Gr.Nth(l, xs) == w : U32}, +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>},
    +run: {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(G.When(T1(), In()), Gr.U(l), 0, 0, L.Puts(Us1(A.Open(w), l, two, b, xs, f), vs), bs) : Maybe<&2, Me.St>}) -> Out(vs, bs, cs, l, f, A.Gives(xs, l)):
  +n = Gr.U(l)
  +c = A.Open(w)
  +o = A.Opens(A.First(l, xs))
  +fr = A.Frees(xs)
  +d = Nat.sub(fr, o)
  +g = Nat.min(c, d)
  +u1 = Us1(c, l, two, b, xs, f)
  +u5 = Us5(g, d, fr, o, u1)
  +l64 = K.le.trans(1n+l, List.length(&2, U32, xs), 64n, inn, len)
  +sl = K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), l64), {==})
  +sj = K.le.trans(List.length(&2, U32, xs), 64n, 448n, len, {==})
  +ge = {Equal.cong(U32, Nat, x => Nat.min(A.Open(x), d), Gr.Nth(l, xs), w, nw) : {A.Gives(xs, l) == g : Nat}}
  %Equal.sym(Nat, A.Gives(xs, l), g, ge) : Out(vs, bs, cs, l, f, _)
  yes.all(vs, bs, cs, l, two, g, f, L.Puts(u5, vs),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(), n, 0, 0, vs, bs), Me.Code.run(G.When(T1(), In()), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(M.Four(), n, 0, 0, L.Puts(u5, vs), bs), run,
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.When(T1(), In()), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(In(), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(M.Four(), n, 0, 0, L.Puts(u5, vs), bs),
        L.if(T1(), In(), Ma.End(), n, u1, vs, bs, 1, True{}, r, {==}, Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_lt(Gr.U(l), Gr.U(List.length(&2, U32, xs))), True{},
          Equal.trans(Bool, U32.is_lt(Gr.U(l), Gr.U(List.length(&2, U32, xs))), Nat.is_lt(l, List.length(&2, U32, xs)), True{}, F.lt.small(l, List.length(&2, U32, xs), sl, sj), K.le.lt(l, List.length(&2, U32, xs), inn))), {==}),
        numbers(vs, bs, l, two, b, xs, f, c, r, len, l64, open.small(w), offers.of(l, vs, bs, xs, Q.answers(l, vs, bs, xs, len, l64))))),
    L.but.known([L.Known{G.KL(), Gr.U(g)}, L.Known{G.KL(), Gr.U(d)}, L.Known{G.KH(), Gr.U(fr)}, L.Known{G.KL(), Gr.U(o)}, L.Known{G.T2(), Gr.U(c)}], Kn(l, two, b, xs, f), Bt.Give.vars(), vs, r, kn, {==}, {==}),
    M.all(l, two, g, f, L.Puts(u5, vs), bs, cs, K.le.trans(g, c, 4n, Mx.min.l(c, d), o4), M.at.puts(u5, vs, l, two, g, f, r, {==}, {==}, {==}, {==}, {==}), (%ge : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; mk)))

def given.no(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +kn: L.Has.all(Kn(l, two, b, xs, f), vs), +z: {A.Gives(xs, l) == 0n : Nat},
    +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, +run: {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{L.Puts(Us1(A.Open(w), l, two, b, xs, f), vs), bs}} : Maybe<&2, Me.St>}) -> Out(vs, bs, cs, l, f, A.Gives(xs, l)):
  +us = Us1(A.Open(w), l, two, b, xs, f)
  %Equal.sym(Nat, A.Gives(xs, l), 0n, z) : Out(vs, bs, cs, l, f, _)
  (L.Puts(us, vs), ((%K.some.inj(Mm.Buffers, bs, cs, (%z : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; mk)) : {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{L.Puts(us, vs), _}} : Maybe<&2, Me.St>}; run),
    ((%Equal.sym(Nat, Nat.add(f, 0n), f, K.add.zero(f)) : Bt.Vars.has(L.Puts(us, vs), G.Fc(), Gr.U(_)); L.knows(us, vs, G.Fc(), Gr.U(f), r, {==}, {==})),
      L.but.known([L.Known{G.T2(), Gr.U(A.Open(w))}], Kn(l, two, b, xs, f), Bt.Give.vars(), vs, r, kn, {==}, {==}))))

def given.if(q: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +kn: L.Has.all(Kn(l, two, b, xs, f), vs), +len: Li.Le(List.length(&2, U32, xs), 64n),
    +inn: Li.Le(1n+l, List.length(&2, U32, xs)), +o4: Li.Le(A.Open(Gr.Nth(l, xs)), 4n), +nw: {Gr.Nth(l, xs) == Bt.Counted(w, e) : U32}, +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: {Has(A.Open(w), w, e) == q : Bool},
    +run: {Me.Code.run(Code(), Gr.U(l), 0, 0, vs, bs) == L.Branch(q, G.When(T1(), In()), Ma.End(), Gr.U(l), L.Puts(Us1(A.Open(w), l, two, b, xs, f), vs), bs) : Maybe<&2, Me.St>}) -> Out(vs, bs, cs, l, f, A.Gives(xs, l)):
  match q:
    case True{}:
      +p = U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535))
      +n = {Equal.trans(U32, Gr.Nth(l, xs), Bt.Counted(w, e), w, nw, counted.yes(p, w, K.and.r(U32.is_ne(Gr.U(A.Open(w)), 0), p, h))) : {Gr.Nth(l, xs) == w : U32}}
      given.yes(vs, bs, cs, l, two, b, e, xs, f, w, r, kn, len, inn, (%n : Li.Le(A.Open(_), 4n); o4), n, mk, run)
    case False{}:
      +p = U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535))
      given.no(vs, bs, cs, l, two, b, xs, f, w, r, kn,
        (%Equal.sym(U32, Gr.Nth(l, xs), Bt.Counted(w, e), nw) : {Nat.min(A.Open(_), Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs)))) == 0n : Nat};
         %Equal.sym(Nat, A.Open(Bt.Counted(w, e)), 0n, open.no(p, w, open.small(w), h)) : {Nat.min(_, Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs)))) == 0n : Nat}; {==}), mk, run)

def given.word(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +r: L.Room(vs), +kn: L.Has.all(Kn(l, two, b, xs, f), vs), +len: Li.Le(List.length(&2, U32, xs), 64n),
    +inn: Li.Le(1n+l, List.length(&2, U32, xs)), +o4: Li.Le(A.Open(Gr.Nth(l, xs)), 4n), +ep: Bt.Slot.is(bs, two, l, 47n, e), +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, h: Word.at(xs, 0n, l, bs, two, b, e)) ->
    Out(vs, bs, cs, l, f, A.Gives(xs, l)):
  match h:
    case (+w, (+s, +nw)):
      +n = Gr.U(l)
      +u1 = Us1(A.Open(w), l, two, b, xs, f)
      +q = Has(A.Open(w), w, e)
      +sl = K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, List.length(&2, U32, xs), 64n, inn, len)), {==})
      +rd = {P.read.at(bs, P.Board(Gr.U(Nat.mul(l, Sl.Slice.size(two))), n, two, b, 0), P.At(l, two, Bt.Place(b, 0n)), w, P.board(Gr.U(Nat.mul(l, Sl.Slice.size(two))), l, two, b, 0n, sl), s) : {Own.word(bs, l, two, b) == Some{w} : Maybe<&2, U32>}}
      +re = {P.read.at(bs, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), 47)), P.At(l, two, 47n), e, P.own(l, two, 47n), ep) : {Epoch.word(bs, l, two) == Some{e} : Maybe<&2, U32>}}
      given.if(q, vs, bs, cs, l, two, b, e, xs, f, w, r, kn, len, inn, o4, nw, mk, {==},
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(), n, 0, 0, vs, bs), Me.Code.run(Rest.code(), n, 0, 0, L.Puts(u1, vs), bs), L.Branch(q, G.When(T1(), In()), Ma.End(), n, L.Puts(u1, vs), bs), start(vs, bs, l, two, b, xs, f, w, r, kn, rd),
          L.if(T0(), G.When(T1(), In()), Ma.End(), n, u1, vs, bs, Me.Bit(q), q, r, {==}, t0(n, vs, bs, A.Open(w), l, two, b, xs, f, w, e, rd, re), L.bit.ne(q))))

def Ends(+c: Sh.Code, +vs: Xs(), +cs: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, +f: Nat, +g: Nat) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, g))) & Bt.Vars.but(Bt.Give.vars(), vs, ws)>

def result(+vs: Xs(), +cs: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, +f: Nat, +g: Nat, h: Ends(Code(), vs, cs, bs, l, f, g)) -> Ends(G.Group.slice(G.Given()), vs, cs, bs, l, f, g):
  %code.is() : Ends(_, vs, cs, bs, l, f, g)
  h

def marks() -> Bt.Marks():
  +vs => +bs => +two => +l => +b => +e => +xs => +f => +cs => +len => +inn => +o4 => _ => +k => +bo => fc => sh => mk =>
    result(vs, cs, bs, l, f, A.Gives(xs, l), given.word(vs, bs, cs, l, two, b, e, xs, f, Fs.room(vs, bs, two, l, b, e, k), known(vs, bs, l, two, b, e, xs, f, k, bo, fc), len, K.lt.le(l, List.length(&2, U32, xs), inn), o4, epoch(vs, bs, l, two, b, e, k), mk,
      word.at(l, xs, 0n, bs, two, b, e, sh, K.lt.le(l, List.length(&2, U32, xs), inn))))
