import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./finds.bend as Fs
import ./questions.bend as Q
import ./places.bend as P
import ./shown.bend as Sw
import ./rooms.bend as Ro
import ./marks.bend as M
import ./gives.bend as Gi
import ./takes_text.bend as T

# A lane goes from the board to its work
# ======================================

def Xs() -> Data:
  List<&2, U32>

# The word that it shows itself
# -----------------------------

def Few(+a: Bool, +c: Bool, +d: Bool, +e: Bool) -> U32:
  U32{WCon{a, WCon{False{}, WCon{c, WCon{d, WCon{e, Word.zero(Nu.n27())}}}}}}

def few(w: U32) -> {U32.and(w, 29) == Few(A.Bit(0n, w), A.Bit(2n, w), A.Bit(3n, w), A.Bit(4n, w)) : U32}:
  match w:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, WCon{+e, +t}}}}}}:
      +z = Word.and(Nu.n27(), t, Word.zero(Nu.n27()))
      +end = Few(a, c, d, e)
      %Equal.sym(Bool, Bool.and(a, True{}), a, K.and.t(a)) : {U32{WCon{_, WCon{Bool.and(b, False{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), WCon{Bool.and(e, True{}), z}}}}}} == end : U32}
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {U32{WCon{a, WCon{_, WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), WCon{Bool.and(e, True{}), z}}}}}} == end : U32}
      %Equal.sym(Bool, Bool.and(c, True{}), c, K.and.t(c)) : {U32{WCon{a, WCon{False{}, WCon{_, WCon{Bool.and(d, True{}), WCon{Bool.and(e, True{}), z}}}}}} == end : U32}
      %Equal.sym(Bool, Bool.and(d, True{}), d, K.and.t(d)) : {U32{WCon{a, WCon{False{}, WCon{c, WCon{_, WCon{Bool.and(e, True{}), z}}}}}} == end : U32}
      %Equal.sym(Bool, Bool.and(e, True{}), e, K.and.t(e)) : {U32{WCon{a, WCon{False{}, WCon{c, WCon{d, WCon{_, z}}}}}} == end : U32}
      %Equal.sym(Word(Nu.n27()), z, Word.zero(Nu.n27()), Wd.and.zero(Nu.n27(), t)) : {U32{WCon{a, WCon{False{}, WCon{c, WCon{d, WCon{e, _}}}}}} == end : U32}
      {==}

def Quiet(+a: Bool, +c: Bool, +d: Bool, +e: Bool) -> Data:
  K.P2({a == False{} : Bool}, {Nat.add(A.One(c), Nat.add(Nat.double(A.One(d)), Nat.double(Nat.double(A.One(e))))) == 0n : Nat})

def quiet.of(a: Bool, c: Bool, d: Bool, e: Bool, h: {U32.is_ne(Few(a, c, d, e), 0) == False{} : Bool}) -> Quiet(a, c, d, e):
  match a c d e:
    case False{} False{} False{} False{}:
      ({==}, {==})
    case False{} False{} False{} True{}:
      K.ft(Quiet(False{}, False{}, False{}, True{}), h)
    case False{} False{} True{} False{}:
      K.ft(Quiet(False{}, False{}, True{}, False{}), h)
    case False{} False{} True{} True{}:
      K.ft(Quiet(False{}, False{}, True{}, True{}), h)
    case False{} True{} False{} False{}:
      K.ft(Quiet(False{}, True{}, False{}, False{}), h)
    case False{} True{} False{} True{}:
      K.ft(Quiet(False{}, True{}, False{}, True{}), h)
    case False{} True{} True{} False{}:
      K.ft(Quiet(False{}, True{}, True{}, False{}), h)
    case False{} True{} True{} True{}:
      K.ft(Quiet(False{}, True{}, True{}, True{}), h)
    case True{} False{} False{} False{}:
      K.ft(Quiet(True{}, False{}, False{}, False{}), h)
    case True{} False{} False{} True{}:
      K.ft(Quiet(True{}, False{}, False{}, True{}), h)
    case True{} False{} True{} False{}:
      K.ft(Quiet(True{}, False{}, True{}, False{}), h)
    case True{} False{} True{} True{}:
      K.ft(Quiet(True{}, False{}, True{}, True{}), h)
    case True{} True{} False{} False{}:
      K.ft(Quiet(True{}, True{}, False{}, False{}), h)
    case True{} True{} False{} True{}:
      K.ft(Quiet(True{}, True{}, False{}, True{}), h)
    case True{} True{} True{} False{}:
      K.ft(Quiet(True{}, True{}, True{}, False{}), h)
    case True{} True{} True{} True{}:
      K.ft(Quiet(True{}, True{}, True{}, True{}), h)

# without these bits the lane is not free and has no offer
def quiet(+w: U32, h: {U32.is_ne(U32.and(w, 29), 0) == False{} : Bool}) -> K.P2({A.Free(w) == False{} : Bool}, {A.Open(w) == 0n : Nat}):
  quiet.of(A.Bit(0n, w), A.Bit(2n, w), A.Bit(3n, w), A.Bit(4n, w), (%few(w) : {U32.is_ne(_, 0) == False{} : Bool}; h))

# Given, for each lane
# --------------------

def none.given(+xs: Xs(), +l: Nat, +h: {A.Open(Gr.Nth(l, xs)) == 0n : Nat}) -> {A.Gives(xs, l) == 0n : Nat}:
  %Equal.sym(Nat, A.Open(Gr.Nth(l, xs)), 0n, h) : {Nat.min(_, Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs)))) == 0n : Nat}
  {==}

def words(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +sl: S.Small(l), +w: U32, +h: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)) -> {Gi.Own.word(bs, l, two, b) == Some{w} : Maybe<&2, U32>}:
  P.read.at(bs, P.Board(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), two, b, 0), P.At(l, two, Bt.Place(b, 0n)), w, P.board(Gr.U(Nat.mul(l, Sl.Slice.size(two))), l, two, b, 0n, sl), h)

def epoch(+bs: Mm.Buffers, +l: Nat, +two: Nat, +e: U32, +h: Bt.Slot.is(bs, two, l, 47n, e)) -> {Gi.Epoch.word(bs, l, two) == Some{e} : Maybe<&2, U32>}:
  P.read.at(bs, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), 47)), P.At(l, two, 47n), e, P.own(l, two, 47n), h)

# a lane that does not count, or has no offer, writes nothing. q: whether it looks at J
def skip.if(q: Bool, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +end: {Me.Code.run(G.When(Gi.T1(), Gi.In()), Gr.U(l), 0, 0, L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs) == Some{Me.St{L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs}} : Maybe<&2, Me.St>},
    run: {Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs) == L.Branch(q, G.When(Gi.T1(), Gi.In()), Ma.End(), Gr.U(l), L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs) : Maybe<&2, Me.St>}) ->
    {Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs}} : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.When(Gi.T1(), Gi.In()), Gr.U(l), 0, 0, L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs), Some{Me.St{L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs}}, run, end)
    case False{}:
      run

def skip(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +kn: L.Has.all(Gi.Kn(l, two, b, xs, f), vs), +sl: S.Small(l), +sj: S.Small(List.length(&2, U32, xs)), +out: {Nat.is_lt(l, List.length(&2, U32, xs)) == False{} : Bool},
    +hw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), +he: Bt.Slot.is(bs, two, l, 47n, e)) -> {Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{L.Puts(Gi.Us1(A.Open(w), l, two, b, xs, f), vs), bs}} : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +u1 = Gi.Us1(A.Open(w), l, two, b, xs, f)
  +q = Gi.Has(A.Open(w), w, e)
  +m = List.length(&2, U32, xs)
  skip.if(q, vs, bs, l, two, b, xs, f, w, r,
    L.if(Gi.T1(), Gi.In(), Ma.End(), n, u1, vs, bs, 0, False{}, r, {==}, Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_lt(Gr.U(l), Gr.U(m)), False{}, Equal.trans(Bool, U32.is_lt(Gr.U(l), Gr.U(m)), Nat.is_lt(l, m), False{}, F.lt.small(l, m, sl, sj), out)), {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Gi.Code(), n, 0, 0, vs, bs), Me.Code.run(Gi.Rest.code(), n, 0, 0, L.Puts(u1, vs), bs), L.Branch(q, G.When(Gi.T1(), Gi.In()), Ma.End(), n, L.Puts(u1, vs), bs), Gi.start(vs, bs, l, two, b, xs, f, w, r, kn, words(vs, bs, l, two, b, sl, w, hw)),
      L.if(Gi.T0(), G.When(Gi.T1(), Gi.In()), Ma.End(), n, u1, vs, bs, Me.Bit(q), q, r, {==}, Gi.t0(n, vs, bs, A.Open(w), l, two, b, xs, f, w, e, words(vs, bs, l, two, b, sl, w, hw), epoch(bs, l, two, e, he)), L.bit.ne(q))))

# in the list or behind it, the lane l marks what it gives
def nth.out(n: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), n)) -> {Gr.Nth(n, xs) == 0 : U32}:
  match n xs:
    case +n Nil{}:
      A.nth.nil(n)
    case 0n Con{+x, +rest}:
      K.ff({Gr.Nth(0n, Con{x, rest}) == 0 : U32}, h)
    case 1n+(+n) Con{+x, +rest}:
      nth.out(n, rest, h)

def given.if(q: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +r: L.Room(vs), +kn: L.Has.all(Gi.Kn(l, two, b, xs, f), vs), +len: Li.Le(List.length(&2, U32, xs), 64n), +l64: Li.Le(1n+l, 64n), +o4: Li.Le(A.Open(Gr.Nth(l, xs)), 4n),
    +hw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), +he: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, +e1: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}) -> Gi.Out(vs, bs, cs, l, f, A.Gives(xs, l)):
  match q:
    case True{}:
      +inn = K.lt.le(l, List.length(&2, U32, xs), e1)
      Gi.given.word(vs, bs, cs, l, two, b, e, xs, f, r, kn, len, inn, o4, he, mk, Sw.word.at(l, xs, 0n, bs, two, b, e, sh, inn))
    case False{}:
      +sl = K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), l64), {==})
      Gi.given.no(vs, bs, cs, l, two, b, xs, f, w, r, kn, none.given(xs, l, (%Equal.sym(U32, Gr.Nth(l, xs), 0, nth.out(l, xs, K.lt.not(l, List.length(&2, U32, xs), e1))) : {A.Open(_) == 0n : Nat}; {==})), mk,
        skip(vs, bs, l, two, b, e, xs, f, w, r, kn, sl, K.le.trans(List.length(&2, U32, xs), 64n, 448n, len, {==}), e1, hw, he))

# all premises in one
def All(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32) -> Data:
  K.P2(L.Room(vs), K.P2(L.Has.all(Con{L.Known{G.Aside(), p}, Gi.Kn(l, two, b, xs, f)}, vs), K.P2(Li.Le(List.length(&2, U32, xs), 64n), K.P2(Li.Le(1n+l, 64n), K.P2(Li.Le(A.Open(Gr.Nth(l, xs)), 4n),
    K.P2(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), K.P2(Bt.Slot.is(bs, two, l, 47n, e), K.P2(Bt.Shown(xs, 0n, bs, two, b, e), {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}))))))))

def given(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, a: All(vs, bs, cs, l, two, b, e, xs, f, p, w)) -> Gi.Out(vs, bs, cs, l, f, A.Gives(xs, l)):
  match a:
    case (r, ((_, kn), (len, (l64, (o4, (hw, (he, (sh, mk)))))))):
      given.if(Nat.is_lt(l, List.length(&2, U32, xs)), vs, bs, cs, l, two, b, e, xs, f, w, r, kn, len, l64, o4, hw, he, sh, mk, {==})

# the variables after a run are one list
def one.end(+m: Maybe<&2, Me.St>, +us: Xs(), +ws: Xs(), +cs: Mm.Buffers, a: {m == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}, b: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {us == ws : Xs()}:
  Equal.cong(Me.St, Xs(), s => Ro.St.vars(s), Me.St{us, cs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{us, cs}, Me.St{ws, cs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, cs}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{us, cs}}, a), b)))

def given.keep.of(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +f: Nat, +g: Nat, +ws: Xs(), +i: U32, +x: U32, +run: {Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +h: Bt.Vars.has(vs, i, x), +n: {Bt.Numbers.has(Bt.Give.vars(), i) == False{} : Bool},
    o: Gi.Out(vs, bs, cs, l, f, g)) -> Bt.Vars.has(ws, i, x):
  match o:
    case (+us, (go, (_, but))):
      %one.end(Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs), us, ws, cs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(Bt.Give.vars(), vs, us, i, x, but, h, n)

# what was known and what Given does not set is known after it
def given.keep(kp: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +a: All(vs, bs, cs, l, two, b, e, xs, f, p, w), +ws: Xs(), +run: {Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
    h: L.Has.all(kp, vs), n: L.Sets.not(kp, Bt.Give.vars())) -> L.Has.all(kp, ws):
  match kp h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h1, h2} Tuple{n1, n2}:
      (given.keep.of(vs, bs, cs, l, f, A.Gives(xs, l), ws, i, x, run, h1, n1, given(vs, bs, cs, l, two, b, e, xs, f, p, w, a)), given.keep(rest, vs, bs, cs, l, two, b, e, xs, f, p, w, a, ws, run, h2, n2))

# The code after Given
# --------------------

def Free.exp() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), G.Bits.mine(G.V(G.FL()), G.V(G.FH())))

def Before.exp() -> Sh.Exp:
  G.Bits.before(G.V(G.FL()), G.V(G.FH()))

def Is.one() -> Sh.Exp:
  Ma.Lt(G.V(G.T2()), G.Offers.all())

def Rec.exp() -> Sh.Exp:
  M.X(G.Board(G.V(G.J()), Ma.Add(G.V(G.T2()), G.K(1))))

def Take(+d: Sh.Code) -> Sh.Code:
  Ma.Let(G.T(), Rec.exp(), d)

def Search(+d: Sh.Code) -> Sh.Code:
  G.Seq(G.Bits.find(), Take(d))

def Ask2(+d: Sh.Code) -> Sh.Code:
  G.When(Is.one(), Search(d))

def Ask1(+d: Sh.Code) -> Sh.Code:
  G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), Ask2(d)))

def Some.exp() -> Sh.Exp:
  M.X(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)))

def Whole(+d: Sh.Code) -> Sh.Code:
  G.When(Some.exp(), G.Seq(Gi.Code(), Ask1(d)))

def slice.when(+t: Sh.Exp, +a: Sh.Code) -> {G.When(M.X(t), G.Group.slice(a)) == G.Group.slice(G.When(t, a)) : Sh.Code}:
  {==}

def slice.seq(+a: Sh.Code, +d: Sh.Code) -> {G.Seq(G.Group.slice(a), G.Group.slice(d)) == G.Group.slice(G.Seq(a, d)) : Sh.Code}:
  {==}

def slice.let(+i: U32, +e: Sh.Exp, +d: Sh.Code) -> {Ma.Let(i, M.X(e), G.Group.slice(d)) == G.Group.slice(Ma.Let(i, e, d)) : Sh.Code}:
  {==}

def find.same() -> {G.Bits.find() == G.Group.slice(G.Bits.find()) : Sh.Code}:
  {==}

def ask.is(+d: Sh.Code) -> {Ask1(G.Group.slice(d)) == G.Group.slice(G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), G.When(Is.one(), G.Seq(G.Bits.find(), Ma.Let(G.T(), G.Board(G.V(G.J()), Ma.Add(G.V(G.T2()), G.K(1))), d)))))) : Sh.Code}:
  +e0 = G.Board(G.V(G.J()), Ma.Add(G.V(G.T2()), G.K(1)))
  +c0 = Ma.Let(G.T(), e0, d)
  +c1 = G.Seq(G.Bits.find(), c0)
  +c2 = G.When(Is.one(), c1)
  +c3 = Ma.Let(G.T2(), Before.exp(), c2)
  %slice.when(Free.exp(), c3) : {Ask1(G.Group.slice(d)) == _ : Sh.Code}
  %slice.let(G.T2(), Before.exp(), c2) : {Ask1(G.Group.slice(d)) == G.When(Free.exp(), _) : Sh.Code}
  %slice.when(Is.one(), c1) : {Ask1(G.Group.slice(d)) == G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), _)) : Sh.Code}
  %slice.seq(G.Bits.find(), c0) : {Ask1(G.Group.slice(d)) == G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), G.When(Is.one(), _))) : Sh.Code}
  %find.same() : {Ask1(G.Group.slice(d)) == G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), G.When(Is.one(), G.Seq(_, G.Group.slice(c0))))) : Sh.Code}
  %slice.let(G.T(), e0, d) : {Ask1(G.Group.slice(d)) == G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), G.When(Is.one(), G.Seq(G.Bits.find(), _)))) : Sh.Code}
  {==}

def En() -> Sh.Code:
  G.Group.slice(G.Enter())

def whole.is() -> {Whole(En()) == G.Group.slice(T.First()) : Sh.Code}:
  +a = G.When(Free.exp(), Ma.Let(G.T2(), Before.exp(), G.When(Is.one(), G.Seq(G.Bits.find(), Ma.Let(G.T(), G.Board(G.V(G.J()), Ma.Add(G.V(G.T2()), G.K(1))), G.Enter())))))
  +e = Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29))
  %slice.when(e, G.Seq(G.Given(), a)) : {Whole(En()) == _ : Sh.Code}
  %slice.seq(G.Given(), a) : {Whole(En()) == G.When(Some.exp(), _) : Sh.Code}
  %Gi.code.is() : {Whole(En()) == G.When(Some.exp(), G.Seq(_, G.Group.slice(a))) : Sh.Code}
  %ask.is(G.Enter()) : {Whole(En()) == G.When(Some.exp(), G.Seq(Gi.Code(), _)) : Sh.Code}
  {==}

# The first question: does it show anything itself
# ------------------------------------------------

def some(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +w: U32, +d: Sh.Code, +r: L.Room(vs), +kn: L.Has.all(Gi.Kn(l, two, b, xs, f), vs), +h: {Gi.Own.word(bs, l, two, b) == Some{w} : Maybe<&2, U32>}) ->
    {Me.Code.run(Whole(d), Gr.U(l), 0, 0, vs, bs) == L.Branch(U32.is_ne(U32.and(w, 29), 0), G.Seq(Gi.Code(), Ask1(d)), Ma.End(), Gr.U(l), vs, bs) : Maybe<&2, Me.St>}:
  +us = Gi.Kn(l, two, b, xs, f)
  +q = U32.is_ne(U32.and(w, 29), 0)
  %L.selfs(us, vs, kn) : {Me.Code.run(Whole(d), Gr.U(l), 0, 0, _, bs) == L.Branch(q, G.Seq(Gi.Code(), Ask1(d)), Ma.End(), Gr.U(l), _, bs) : Maybe<&2, Me.St>}
  L.if(Some.exp(), G.Seq(Gi.Code(), Ask1(d)), Ma.End(), Gr.U(l), us, vs, bs, U32.and(w, 29), q, r, {==},
    (%Equal.sym(Maybe<&2, U32>, Gi.Own.word(bs, l, two, b), Some{w}, h) : {Maybe.bind(&2, U32, U32, _, a => Some{U32.and(a, 29)}) == Some{U32.and(w, 29)} : Maybe<&2, U32>}; {==}), {==})

# The second one: does it take work, and is it free
# -------------------------------------------------

def Kn2(+l: Nat, +p: U32, +xs: Xs()) -> L.Sets():
  Con{L.Known{G.Aside(), p}, Q.Known(l, xs)}

def Lent.is(+l: Nat, +p: U32) -> Bool:
  U32.is_ne(U32.or(Gr.U(l), p), 0)

def free.value(+t: U32, +m: Maybe<&2, U32>, +y: Bool, +x: Bool, +e: {m == Some{Me.Bit(x)} : Maybe<&2, U32>}) -> {Maybe.bind(&2, U32, U32, m, a => Some{U32.and(Me.Bit(y), a)}) == Some{Me.Bit(y && x)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, m, Some{Me.Bit(x)}, e) : {Maybe.bind(&2, U32, U32, _, a => Some{U32.and(Me.Bit(y), a)}) == Some{Me.Bit(y && x)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, v => Some{v}, U32.and(Me.Bit(y), Me.Bit(x)), Me.Bit(y && x), Gi.and.bits(y, x))

def ask.free(+ws: Xs(), +bs: Mm.Buffers, +l: Nat, +p: U32, +xs: Xs(), +d: Sh.Code, +r: L.Room(ws), +kn: L.Has.all(Kn2(l, p, xs), ws), an: Q.Answers(l, ws, bs, xs)) ->
    {Me.Code.run(Ask1(d), Gr.U(l), 0, 0, ws, bs) == L.Branch(Lent.is(l, p) && A.Free(Gr.Nth(l, xs)), Ma.Let(G.T2(), Before.exp(), Ask2(d)), Ma.End(), Gr.U(l), ws, bs) : Maybe<&2, Me.St>}:
  match an:
    case (+mi, _):
      +us = Kn2(l, p, xs)
      +n = Gr.U(l)
      +y = Lent.is(l, p)
      +x = A.Free(Gr.Nth(l, xs))
      %L.selfs(us, ws, kn) : {Me.Code.run(Ask1(d), n, 0, 0, _, bs) == L.Branch(y && x, Ma.Let(G.T2(), Before.exp(), Ask2(d)), Ma.End(), n, _, bs) : Maybe<&2, Me.St>}
      L.if(Free.exp(), Ma.Let(G.T2(), Before.exp(), Ask2(d)), Ma.End(), n, us, ws, bs, Me.Bit(y && x), y && x, r, {==}, free.value(n, L.Ev(Q.Mine.exp(), n, Q.Known(l, xs), ws, bs), y, x, mi), L.bit.ne(y && x))

# The third one: is there an offer for it
# ---------------------------------------

def Kn3(+l: Nat, +p: U32, +xs: Xs()) -> L.Sets():
  Con{L.Known{G.T2(), Gr.U(A.Frees(A.First(l, xs)))}, Kn2(l, p, xs)}

def first.short(l: Nat, xs: Xs()) -> Li.Le(List.length(&2, U32, A.First(l, xs)), List.length(&2, U32, xs)):
  match l xs:
    case 0n +xs:
      K.le.of_zero(List.length(&2, U32, xs))
    case 1n+(+l) Nil{}:
      {==}
    case 1n+(+l) Con{+x, +rest}:
      first.short(l, rest)

def small.rank(+l: Nat, +xs: Xs(), +len: Li.Le(List.length(&2, U32, xs), 64n)) -> S.Small(A.Frees(A.First(l, xs))):
  +ys = A.First(l, xs)
  K.le.trans(A.Frees(ys), List.length(&2, U32, ys), 448n, S.frees.le(ys), K.le.trans(List.length(&2, U32, ys), List.length(&2, U32, xs), 448n, first.short(l, xs), K.le.trans(List.length(&2, U32, xs), 64n, 448n, len, {==})))

def ask.offer(+ws: Xs(), +bs: Mm.Buffers, +l: Nat, +p: U32, +xs: Xs(), +d: Sh.Code, +r: L.Room(ws), +kn: L.Has.all(Kn2(l, p, xs), ws), +len: Li.Le(List.length(&2, U32, xs), 64n), an: Q.Answers(l, ws, bs, xs)) ->
    {Me.Code.run(Ma.Let(G.T2(), Before.exp(), Ask2(d)), Gr.U(l), 0, 0, ws, bs) == L.Branch(Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)), Search(d), Ma.End(), Gr.U(l), L.Puts(Kn3(l, p, xs), ws), bs) : Maybe<&2, Me.St>}:
  match an:
    case (_, (+be, _)):
      +us = Kn2(l, p, xs)
      +u3 = Kn3(l, p, xs)
      +n = Gr.U(l)
      +rk = A.Frees(A.First(l, xs))
      +o = A.Opens(xs)
      +q = Nat.is_lt(rk, o)
      +sr = {small.rank(l, xs, len) : S.Small(rk)}
      %L.selfs(us, ws, kn) : {Me.Code.run(Ma.Let(G.T2(), Before.exp(), Ask2(d)), n, 0, 0, _, bs) == L.Branch(q, Search(d), Ma.End(), n, L.Puts(u3, ws), bs) : Maybe<&2, Me.St>}
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Ma.Let(G.T2(), Before.exp(), Ask2(d)), n, 0, 0, L.Puts(us, ws), bs), Me.Code.run(Ask2(d), n, 0, 0, L.Puts(u3, ws), bs), L.Branch(q, Search(d), Ma.End(), n, L.Puts(u3, ws), bs), L.set(G.T2(), Before.exp(), Ask2(d), n, us, ws, bs, Gr.U(rk), r, {==}, be),
        L.if(Is.one(), Search(d), Ma.End(), n, u3, ws, bs, Me.Bit(q), q, r, {==},
          (%Equal.sym(Maybe<&2, U32>, L.Ev(G.Offers.all(), n, Q.Known(l, xs), ws, bs), Some{Gr.U(o)}, Q.opens.all(l, ws, bs, xs, len)) : {Maybe.bind(&2, U32, U32, _, a => Some{Me.Bit(U32.is_lt(Gr.U(rk), a))}) == Some{Me.Bit(q)} : Maybe<&2, U32>};
           Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_lt(Gr.U(rk), Gr.U(o)), q, F.lt.small(rk, o, sr, S.opens.small(xs, len)))), L.bit.ne(q)))
