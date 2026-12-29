import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../Shader/proofs/meaning.bend as Me
import ../operand.bend as O
import ../../../../../Shared/proofs/linear.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./finish.bend as Fi

# Whether the machine rounds up
# =============================

# A half or more
# --------------

# the last 8 digits are more than 128, or 128 when the digit b8 before them is 1
def Tie(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool) -> Bool:
  Bool.not(Bool.xor(U32.is_lt(128, U32.add(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(b8))), Bool.and(b7, Bool.or(Bool.or(Bool.or(b0, Bool.or(b1, Bool.or(b2, Bool.or(b3, Bool.or(b4, Bool.or(b5, False{})))))), b6), b8))))

def Tie.of(bs: List<&2, Bool>) -> Bool:
  match bs:
    case [b0, b1, b2, b3, b4, b5, b6, b7, b8]:
      Tie(b0, b1, b2, b3, b4, b5, b6, b7, b8)
    case _:
      True{}

# Tie holds for each list of k more bits and bs
def All(k: Nat, +bs: List<&2, Bool>) -> Bool:
  match k:
    case 0n:
      Tie.of(bs)
    case 1n++p:
      Bool.and(All(p, Con{False{}, bs}), All(p, Con{True{}, bs}))

def Onto(xs: List<&2, Bool>, ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Onto(rest, Con{x, ys})

def all(xs: List<&2, Bool>, +bs: List<&2, Bool>, +h: {All(K.len(Bool, xs), bs) == True{} : Bool}) -> {Tie.of(Onto(xs, bs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{False{}, +rest}:
      all(rest, Con{False{}, bs}, K.and.l(All(K.len(Bool, rest), Con{False{}, bs}), All(K.len(Bool, rest), Con{True{}, bs}), h))
    case Con{True{}, +rest}:
      all(rest, Con{True{}, bs}, K.and.r(All(K.len(Bool, rest), Con{False{}, bs}), All(K.len(Bool, rest), Con{True{}, bs}), h))

def same(a: Bool, b: Bool, h: {Bool.not(Bool.xor(a, b)) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def tie(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool) -> {U32.is_lt(128, U32.add(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(b8))) == Bool.and(b7, Bool.or(Bool.or(Bool.or(b0, Bool.or(b1, Bool.or(b2, Bool.or(b3, Bool.or(b4, Bool.or(b5, False{})))))), b6), b8)) : Bool}:
  same(U32.is_lt(128, U32.add(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(b8))), Bool.and(b7, Bool.or(Bool.or(Bool.or(b0, Bool.or(b1, Bool.or(b2, Bool.or(b3, Bool.or(b4, Bool.or(b5, False{})))))), b6), b8)),
    all([b8, b7, b6, b5, b4, b3, b2, b1, b0], Nil{}, {==}))

def open(+f: Nat) -> {N.from(32n, f) == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}:
  %Equal.sym(Word(32n), N.from(32n, f), WCon{Q.odd(f), N.from(31n, Q.half(f))}, Q.from.half(f, 31n)) : {_ == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(31n), N.from(31n, Q.half(f)), WCon{Q.odd(Q.half(f)), N.from(30n, Q.half(Q.half(f)))}, Q.from.half(Q.half(f), 30n)) : {WCon{Q.odd(f), _} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(30n), N.from(30n, Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(f))), N.from(29n, Q.half(Q.half(Q.half(f))))}, Q.from.half(Q.half(Q.half(f)), 29n)) : {WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), _}} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(29n), N.from(29n, Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), N.from(28n, Q.half(Q.half(Q.half(Q.half(f)))))}, Q.from.half(Q.half(Q.half(Q.half(f))), 28n)) : {WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), _}}} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(28n), N.from(28n, Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), N.from(27n, Q.half(Q.half(Q.half(Q.half(Q.half(f))))))}, Q.from.half(Q.half(Q.half(Q.half(Q.half(f)))), 27n)) : {WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), _}}}} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(27n), N.from(27n, Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), N.from(26n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))}, Q.from.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))), 26n)) : {WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), _}}}}} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(26n), N.from(26n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), N.from(25n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))}, Q.from.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), 25n)) : {WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), _}}}}}} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  %Equal.sym(Word(25n), N.from(25n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}, Q.from.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), 24n)) : {WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), _}}}}}}} == WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}} : Word(32n)}
  {==}

# the first bit of a number
def first.bit(b: Bool) -> {U32{WCon{Bool.and(b, True{}), Word.zero(31n)}} == Me.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def first(+n: Nat) -> {U32.and(Gr.U(n), 1) == Me.Bit(Q.odd(n)) : U32}:
  %Equal.sym(Word(32n), N.from(32n, n), WCon{Q.odd(n), N.from(31n, Q.half(n))}, Q.from.half(n, 31n)) : {U32.and(U32{_}, 1) == Me.Bit(Q.odd(n)) : U32}
  %Equal.sym(Word(31n), Word.and(31n, N.from(31n, Q.half(n)), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, N.from(31n, Q.half(n)))) : {U32{WCon{Bool.and(Q.odd(n), True{}), _}} == Me.Bit(Q.odd(n)) : U32}
  first.bit(Q.odd(n))

def up.lose(+f: Nat) -> {Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(Q.odd(Q.half(f)), Bool.or(Q.odd(Q.half(Q.half(f))), Bool.or(Q.odd(Q.half(Q.half(Q.half(f)))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), False{})))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))) == Fi.Up(Dg.Lose(6n, f)) : Bool}:
  %Equal.sym(Nat, Q.half(Q.half(Dg.Lose(6n, f))), Q.halved(8n, f), Dg.halved.lose(1n, 6n, f)) : {Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(Q.odd(Q.half(f)), Bool.or(Q.odd(Q.half(Q.half(f))), Bool.or(Q.odd(Q.half(Q.half(Q.half(f)))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), False{})))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))) == Bool.and(Q.odd(Q.half(Dg.Lose(6n, f))), Bool.or(Q.odd(Dg.Lose(6n, f)), Q.odd(_))) : Bool}
  %Equal.sym(Nat, Q.half(Dg.Lose(6n, f)), Q.halved(7n, f), Dg.halved.lose(0n, 6n, f)) : {Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(Q.odd(Q.half(f)), Bool.or(Q.odd(Q.half(Q.half(f))), Bool.or(Q.odd(Q.half(Q.half(Q.half(f)))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), False{})))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))) == Bool.and(Q.odd(_), Bool.or(Q.odd(Dg.Lose(6n, f)), Q.odd(Q.halved(8n, f)))) : Bool}
  %Equal.sym(Nat, Dg.Lose(6n, f), Dg.Jam(Dg.Lost(6n, f), Q.halved(6n, f)), Dg.lose.is(5n, f)) : {Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(Q.odd(Q.half(f)), Bool.or(Q.odd(Q.half(Q.half(f))), Bool.or(Q.odd(Q.half(Q.half(Q.half(f)))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), False{})))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))) == Bool.and(Q.odd(Q.halved(7n, f)), Bool.or(Q.odd(_), Q.odd(Q.halved(8n, f)))) : Bool}
  %Equal.sym(Bool, Q.odd(Dg.Jam(Dg.Lost(6n, f), Q.halved(6n, f))), Bool.or(Dg.Lost(6n, f), Q.odd(Q.halved(6n, f))), Dg.jam.odd(Dg.Lost(6n, f), Q.halved(6n, f))) : {Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(Q.odd(Q.half(f)), Bool.or(Q.odd(Q.half(Q.half(f))), Bool.or(Q.odd(Q.half(Q.half(Q.half(f)))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), Bool.or(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), False{})))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))) == Bool.and(Q.odd(Q.halved(7n, f)), Bool.or(_, Q.odd(Q.halved(8n, f)))) : Bool}
  {==}

def More(+f: U32) -> Bool:
  U32.is_lt(128, U32.add(U32.and(f, 255), U32.and(O.Right(f, 8n), 1)))

def up(+f: Nat, +h: Nu.Fits(f)) -> {More(Gr.U(f)) == Fi.Up(Dg.Lose(6n, f)) : Bool}:
  %Equal.sym(U32, O.Right(Gr.U(f), 8n), Gr.U(Q.halved(8n, f)), Nu.right(8n, f, h)) : {U32.is_lt(128, U32.add(U32.and(Gr.U(f), 255), U32.and(_, 1))) == Fi.Up(Dg.Lose(6n, f)) : Bool}
  %Equal.sym(U32, U32.and(Gr.U(Q.halved(8n, f)), 1), Me.Bit(Q.odd(Q.halved(8n, f))), first(Q.halved(8n, f))) : {U32.is_lt(128, U32.add(U32.and(Gr.U(f), 255), _)) == Fi.Up(Dg.Lose(6n, f)) : Bool}
  %Equal.sym(Word(32n), N.from(32n, f), WCon{Q.odd(f), WCon{Q.odd(Q.half(f)), WCon{Q.odd(Q.half(Q.half(f))), WCon{Q.odd(Q.half(Q.half(Q.half(f)))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), WCon{Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))))}}}}}}}}, open(f)) : {U32.is_lt(128, U32.add(U32.and(U32{_}, 255), Me.Bit(Q.odd(Q.halved(8n, f))))) == Fi.Up(Dg.Lose(6n, f)) : Bool}
  %Equal.sym(Word(24n), Word.and(24n, N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))), Word.zero(24n)), Word.zero(24n), W.and.zero(24n, N.from(24n, Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))) : {U32.is_lt(128, U32.add(U32{WCon{Bool.and(Q.odd(f), True{}), WCon{Bool.and(Q.odd(Q.half(f)), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(f))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(f)))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), True{}), _}}}}}}}}}, Me.Bit(Q.odd(Q.halved(8n, f))))) == Fi.Up(Dg.Lose(6n, f)) : Bool}
  %up.lose(f) : {U32.is_lt(128, U32.add(U32{WCon{Bool.and(Q.odd(f), True{}), WCon{Bool.and(Q.odd(Q.half(f)), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(f))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(f)))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), True{}), WCon{Bool.and(Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(Q.odd(Q.halved(8n, f))))) == _ : Bool}
  tie(Q.odd(f), Q.odd(Q.half(f)), Q.odd(Q.half(Q.half(f))), Q.odd(Q.half(Q.half(Q.half(f)))), Q.odd(Q.half(Q.half(Q.half(Q.half(f))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f)))))))), Q.odd(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(Q.half(f))))))))))
