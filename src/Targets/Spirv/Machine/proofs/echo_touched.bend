import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_touched.bend as At
import ./echo_text.bend as X
import ./echo.bend as Ec
import ./together.bend as T
import ./zones.bend as Zo

# What a lane touches when it says a word a second time
# =====================================================
#
# Echo of ../group.bend. The lane reads its own words At.echo. It writes the record only when the word is of the bank that this dispatch does not read: so no lane can read the word at the same time. b: the bank that this
# dispatch reads, c: the bank of the word that is still to be said.

def Asks(+q: U32) -> At.Site:
  At.Site{False{}, V.Spot{1n, q}}

# the reads of the question
def Looks() -> At.Places():
  [Asks(104), Asks(104)]

def Says(m: Maybe<&2, Bool>) -> At.Places():
  match m:
    case Some{+c}:
      [Asks(104), Asks(105), At.Site{True{}, V.Spot{2n, U32.add(2, Me.Bit(c))}}, At.Site{True{}, V.Spot{1n, 104}}]
    case None{}:
      Nil{}

def Places(+m: Maybe<&2, Bool>, +b: Bool) -> At.Places():
  At.And(Looks(), Bool.pick(At.Places(), X.Now(m, b), Says(m), Nil{}))

# Its proof
# ---------

# the places, when the word that At.echo names has the first bit h
def Tail(+h: U32, +k: U32, +c: Bool, +b: Bool, +x: U32, +u0: U32, +u1: U32, +rs: A.Areas()) -> At.Places():
  At.And(Looks(), At.Then(A.Val, Maybe.bind(&2, A.Val, A.Val, A.Nums(Me.Bin.eval(Sh.Bin.ne{}, h, k)), +v => A.Op(False{}, Sh.Bin.and{}, A.Num{1}, v, rs)),
    +v => At.And(Bool.pick(At.Places(), U32.is_ne(A.Real(v, rs), 0), Says(Some{c}), Nil{}), At.Then(R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(A.Real(v, rs), 0), Some{X.After(Some{c}, Bool.not(c), x, u0, u1)}, Some{R.State{Nil{}, X.Words(X.Owes(Some{c}), x, u0, u1)}}), y => Nil{}))))

def sites(m: Maybe<&2, Bool>, b: Bool, +s: U32, +links: Nat, +o: Nat, +x: U32, +u0: U32, +u1: U32) -> {At.Sites(G.Echo(), Nil{}, X.Facts(s, b), X.Words(X.Owes(m), x, u0, u1), X.Areas(links, o)) == Places(m, b) : At.Places()}:
  match m b:
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}
    case Some{False{}} False{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 2), 1), 0, Ec.bank(False{}, o)) : {Tail(_, 0, False{}, False{}, x, u0, u1, X.Areas(links, o)) == Places(Some{False{}}, False{}) : At.Places()}
      {==}
    case Some{False{}} True{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 2), 1), 0, Ec.bank(False{}, o)) : {Tail(_, 1, False{}, True{}, x, u0, u1, X.Areas(links, o)) == Places(Some{False{}}, True{}) : At.Places()}
      {==}
    case Some{True{}} False{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 3), 1), 1, Ec.bank(True{}, o)) : {Tail(_, 0, True{}, False{}, x, u0, u1, X.Areas(links, o)) == Places(Some{True{}}, False{}) : At.Places()}
      {==}
    case Some{True{}} True{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 3), 1), 1, Ec.bank(True{}, o)) : {Tail(_, 1, True{}, True{}, x, u0, u1, X.Areas(links, o)) == Places(Some{True{}}, True{}) : At.Places()}
      {==}

def silent.sites(b: Bool, +s: U32, +links: Nat, +y: U32) -> {At.Sites(G.Echo(), Nil{}, X.Facts(s, b), X.Silent.words(y), X.Silent.areas(links)) == [Asks(104), Asks(104)] : At.Places()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a lane that has a word to say again touches these places
def echo(+vs: At.Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +b: Bool, +m: Maybe<&2, Bool>, +x: U32, +u0: U32, +u1: U32, +i: U32, +j: U32, +zs: Zo.Zones(), +fi: A.Areas.fine(X.Areas(links, o)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b), X.Areas(links, o)), vs),
  +al: V.All(X.Words(X.Owes(m), x, u0, u1), X.Areas(links, o), s, bs), +mi: R.Miss(X.Words(X.Owes(m), x, u0, u1), X.Areas(links, o), s, i, j), +h: At.All(Places(m, b), X.Areas(links, o), s, zs)) -> Zo.Inside(T.Code.touches(G.Group.slice(G.Echo()), l, 0, 0, vs, bs), zs):
  At.touched(G.Echo(), l, Nil{}, vs, X.Facts(s, b), X.Words(X.Owes(m), x, u0, u1), bs, X.After(m, b, x, u0, u1), X.Areas(links, o), s, i, j, zs, r, fi, (ha, ({==}, (V.known(X.Facts(s, b), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), mi, Ec.goes(m, b, s, links, o, x, u0, u1),
    (%Equal.sym(At.Places(), At.Sites(G.Echo(), Nil{}, X.Facts(s, b), X.Words(X.Owes(m), x, u0, u1), X.Areas(links, o)), Places(m, b), sites(m, b, s, links, o, x, u0, u1)) : At.All(_, X.Areas(links, o), s, zs); h))

# LAW: and one that has none reads its own word
def silent(+vs: At.Xs(), +bs: Mm.Buffers, +links: Nat, +s: U32, +l: U32, +b: Bool, +y: U32, +i: U32, +j: U32, +zs: Zo.Zones(), +fi: A.Areas.fine(X.Silent.areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b), X.Silent.areas(links)), vs), +al: V.All(X.Silent.words(y), X.Silent.areas(links), s, bs),
  +mi: R.Miss(X.Silent.words(y), X.Silent.areas(links), s, i, j), +h: At.All([Asks(104), Asks(104)], X.Silent.areas(links), s, zs)) -> Zo.Inside(T.Code.touches(G.Group.slice(G.Echo()), l, 0, 0, vs, bs), zs):
  At.touched(G.Echo(), l, Nil{}, vs, X.Facts(s, b), X.Silent.words(y), bs, R.State{Nil{}, X.Silent.words(y)}, X.Silent.areas(links), s, i, j, zs, r, fi, (ha, ({==}, (V.known(X.Facts(s, b), vs, G.Base(), A.Num{s}, X.Silent.areas(links), ha, {==}), al))), mi, Ec.goes.silent(b, s, links, y),
    (%Equal.sym(At.Places(), At.Sites(G.Echo(), Nil{}, X.Facts(s, b), X.Silent.words(y), X.Silent.areas(links)), [Asks(104), Asks(104)], silent.sites(b, s, links, y)) : At.All(_, X.Silent.areas(links), s, zs); h))

# LEMMA: when this dispatch reads the bank of the word, the lane only reads its own words
def waits(+c: Bool) -> {Places(Some{c}, c) == Looks() : At.Places()}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}
