import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./echo_text.bend as X
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as N

# Echo is a computation
# =====================

# the first bit of a number
def bit.nat(+n: Nat) -> {U.Bit(Gr.U(n)) == No.odd(n) : Bool}:
  Equal.cong(Word(32n), Bool, w => U.Bit(U32{w}), N.from(32n, n), WCon{No.odd(n), N.from(31n, No.half(n))}, No.from.half(n, 31n))

def odd.double(n: Nat) -> {No.odd(Nat.double(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      odd.double(p)

def odd.next(n: Nat) -> {No.odd(1n+Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      odd.next(p)

# the word 2 + c of a record has the bank c as its first bit
def bank(c: Bool, +o: Nat) -> {U32.and(U32.add(Gr.U(Nat.double(o)), U32.add(2, Me.Bit(c))), 1) == Me.Bit(c) : U32}:
  match c:
    case False{}:
      %Gr.nat(Nat.double(o), 2n) : {U32.and(_, 1) == 0 : U32}
      %Equal.sym(Nat, Nat.add(Nat.double(o), 2n), 2n+Nat.double(o), K.add.comm(Nat.double(o), 2n)) : {U32.and(Gr.U(_), 1) == 0 : U32}
      Equal.trans(U32, U32.and(Gr.U(2n+Nat.double(o)), 1), Bool.to_u32(U.Bit(Gr.U(2n+Nat.double(o)))), 0, U.and.one(Gr.U(2n+Nat.double(o))),
        Equal.cong(Bool, U32, b => Bool.to_u32(b), U.Bit(Gr.U(2n+Nat.double(o))), False{}, Equal.trans(Bool, U.Bit(Gr.U(2n+Nat.double(o))), No.odd(2n+Nat.double(o)), False{}, bit.nat(2n+Nat.double(o)), odd.double(o))))
    case True{}:
      %Gr.nat(Nat.double(o), 3n) : {U32.and(_, 1) == 1 : U32}
      %Equal.sym(Nat, Nat.add(Nat.double(o), 3n), 3n+Nat.double(o), K.add.comm(Nat.double(o), 3n)) : {U32.and(Gr.U(_), 1) == 1 : U32}
      Equal.trans(U32, U32.and(Gr.U(3n+Nat.double(o)), 1), Bool.to_u32(U.Bit(Gr.U(3n+Nat.double(o)))), 1, U.and.one(Gr.U(3n+Nat.double(o))),
        Equal.cong(Bool, U32, b => Bool.to_u32(b), U.Bit(Gr.U(3n+Nat.double(o))), True{}, Equal.trans(Bool, U.Bit(Gr.U(3n+Nat.double(o))), No.odd(3n+Nat.double(o)), True{}, bit.nat(3n+Nat.double(o)), odd.next(o))))

# what comes after the question. h: the first bit of the word that At.echo names
def Tail(+h: U32, +k: U32, +c: Bool, +b: Bool, +x: U32, +u0: U32, +u1: U32) -> Maybe<&2, R.State>:
  Maybe.bind(&2, A.Val, R.State, Maybe.bind(&2, A.Val, A.Val, A.Nums(Me.Bin.eval(Sh.Bin.ne{}, h, k)), +v => A.Op(False{}, Sh.Bin.and{}, A.Num{1}, v, Nil{})),
    +v => Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(A.Real(v, Nil{}), 0), Some{X.After(Some{c}, Bool.not(c), x, u0, u1)}, Some{R.State{Nil{}, X.Words(X.Owes(Some{c}), x, u0, u1)}}), +z => Some{R.State{R.State.us(z), R.State.ps(z)}}))

# the run in the calculus
def goes(m: Maybe<&2, Bool>, b: Bool, +s: U32, +links: Nat, +o: Nat, +x: U32, +u0: U32, +u1: U32) -> {R.Go(G.Echo(), Nil{}, X.Facts(s, b), X.Words(X.Owes(m), x, u0, u1), X.Areas(links, o)) == Some{X.After(m, b, x, u0, u1)} : Maybe<&2, R.State>}:
  match m b:
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}
    case Some{False{}} False{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 2), 1), 0, bank(False{}, o)) : {Tail(_, 0, False{}, False{}, x, u0, u1) == Some{X.After(Some{False{}}, False{}, x, u0, u1)} : Maybe<&2, R.State>}
      {==}
    case Some{False{}} True{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 2), 1), 0, bank(False{}, o)) : {Tail(_, 1, False{}, True{}, x, u0, u1) == Some{X.After(Some{False{}}, True{}, x, u0, u1)} : Maybe<&2, R.State>}
      {==}
    case Some{True{}} False{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 3), 1), 1, bank(True{}, o)) : {Tail(_, 0, True{}, False{}, x, u0, u1) == Some{X.After(Some{True{}}, False{}, x, u0, u1)} : Maybe<&2, R.State>}
      {==}
    case Some{True{}} True{}:
      %Equal.sym(U32, U32.and(U32.add(Gr.U(Nat.double(o)), 3), 1), 1, bank(True{}, o)) : {Tail(_, 1, True{}, True{}, x, u0, u1) == Some{X.After(Some{True{}}, True{}, x, u0, u1)} : Maybe<&2, R.State>}
      {==}

def proven() -> X.Echoes():
  +vs => +bs => +links => +o => +s => +l => +b => +m => +x => +u0 => +u1 => +i => +j => +fi => +r => +ha => +al => +mi =>
    R.go(G.Echo(), l, Nil{}, vs, X.Facts(s, b), X.Words(X.Owes(m), x, u0, u1), bs, X.After(m, b, x, u0, u1), X.Areas(links, o), s, i, j, r, fi, (ha, ({==}, (V.known(X.Facts(s, b), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), mi, goes(m, b, s, links, o, x, u0, u1))

def goes.silent(b: Bool, +s: U32, +links: Nat, +y: U32) -> {R.Go(G.Echo(), Nil{}, X.Facts(s, b), X.Silent.words(y), X.Silent.areas(links)) == Some{R.State{Nil{}, X.Silent.words(y)}} : Maybe<&2, R.State>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def silent() -> X.Silent():
  +vs => +bs => +links => +s => +l => +b => +y => +i => +j => +fi => +r => +ha => +al => +mi =>
    R.go(G.Echo(), l, Nil{}, vs, X.Facts(s, b), X.Silent.words(y), bs, R.State{Nil{}, X.Silent.words(y)}, X.Silent.areas(links), s, i, j, r, fi, (ha, ({==}, (V.known(X.Facts(s, b), vs, G.Base(), A.Num{s}, X.Silent.areas(links), ha, {==}), al))), mi, goes.silent(b, s, links, y))
