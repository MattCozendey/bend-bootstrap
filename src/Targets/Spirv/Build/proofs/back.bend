# A module that is written from its end on has the same bytes
# ==========================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32_group.bend as G
import ../../Shader/impl.bend as Sh
import ../impl.bend as Bui
import ../group.bend as Bg

def Us() -> Data:
  List<&2, U32>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Size(ws: Us()) -> U32:
  U32.from_nat(List.length(&2, U32, ws))

def Then(xs: Us(), ys: Us()) -> Us():
  List.append(&2, U32, xs, ys)

# The statements
# --------------

# the words of the module of a shader are those of Sh.Dispatch.words
def Back.words() -> Type:
  @+s: Sh.Shader -> {Sh.Out.words(Bg.Shader.back(s)) == Sh.Dispatch.words(s) : Us()}

# a program with two modules is the number of its modules, the size of each one, the words of each one, and the code
def Back.two() -> Type:
  @+a: Sh.Shader -> @+b: Sh.Shader -> @+code: Us() -> {Bg.Two.bytes(Bg.Shader.back(a), Bg.Shader.back(b), code) ==
    Bui.Words.bytes(Con{2, Con{Size(Sh.Dispatch.words(a)), Con{Size(Sh.Dispatch.words(b)), Then(Sh.Dispatch.words(a), Then(Sh.Dispatch.words(b), code))}}}, Nil{}) : Bytes()}

# Proofs
# ------

def words.of(s: Sh.Shader) -> {Sh.Out.words(Bg.Shader.back(s)) == Sh.Dispatch.words(s) : Us()}:
  match s:
    case Sh.Shader{+n, +a, +t, +b, +c}:
      {==}

def words() -> Back.words():
  +s => words.of(s)

def bytes.go(ws: Us(), +acc: Us(), +r: Bytes()) -> {Bg.Back.bytes(ws, Bui.Words.bytes(acc, r)) == Bui.Words.bytes(List.reverse.go(&2, U32, ws, acc), r) : Bytes()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      bytes.go(rest, Con{x, acc}, r)

def module(o: Sh.Out, +r: Bytes()) -> {Bg.Module.bytes(o, r) == Bui.Words.bytes(Sh.Out.words(o), r) : Bytes()}:
  match o:
    case Sh.Out{+n, +ws}:
      Equal.cong(Bytes(), Bytes(), z => Bui.U32.bytes(119734787, Bui.U32.bytes(66816, Bui.U32.bytes(0, Bui.U32.bytes(n, Bui.U32.bytes(0, z))))), Bg.Back.bytes(ws, r), Bui.Words.bytes(List.reverse(&2, U32, ws), r), bytes.go(ws, Nil{}, r))

def len.go(ws: Us(), +acc: Us()) -> {List.length(&2, U32, List.reverse.go(&2, U32, ws, acc)) == Nat.add(List.length(&2, U32, ws), List.length(&2, U32, acc)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, List.length(&2, U32, List.reverse.go(&2, U32, rest, Con{x, acc})), Nat.add(List.length(&2, U32, rest), 1n+List.length(&2, U32, acc)), 1n+Nat.add(List.length(&2, U32, rest), List.length(&2, U32, acc)),
        len.go(rest, Con{x, acc}), K.add.succ(List.length(&2, U32, rest), List.length(&2, U32, acc)))

def five(+k: Nat) -> {U32.add(5, U32.from_nat(k)) == U32.from_nat(5n+k) : U32}:
  %Equal.sym(U32, U32.from_nat(k), G.U(k), N.u32.from(k)) : {U32.add(5, _) == U32.from_nat(5n+k) : U32}
  %Equal.sym(U32, U32.from_nat(5n+k), G.U(5n+k), N.u32.from(5n+k)) : {U32.add(5, G.U(k)) == _ : U32}
  Equal.sym(U32, G.U(5n+k), U32.add(G.U(5n), G.U(k)), G.nat(5n, k))

def size(o: Sh.Out) -> {Bg.Module.size(o) == Size(Sh.Out.words(o)) : U32}:
  match o:
    case Sh.Out{+n, +ws}:
      Equal.trans(U32, U32.add(5, U32.from_nat(List.length(&2, U32, ws))), U32.from_nat(5n+List.length(&2, U32, ws)), Size(Sh.Out.words(Sh.Out{n, ws})), five(List.length(&2, U32, ws)),
        Equal.cong(Nat, U32, z => U32.from_nat(5n+z), List.length(&2, U32, ws), List.length(&2, U32, List.reverse(&2, U32, ws)),
          Equal.sym(Nat, List.length(&2, U32, List.reverse(&2, U32, ws)), List.length(&2, U32, ws), Equal.trans(Nat, List.length(&2, U32, List.reverse(&2, U32, ws)), Nat.add(List.length(&2, U32, ws), 0n), List.length(&2, U32, ws), len.go(ws, Nil{}), K.add.zero(List.length(&2, U32, ws))))))

def then(xs: Us(), +ys: Us(), +r: Bytes()) -> {Bui.Words.bytes(xs, Bui.Words.bytes(ys, r)) == Bui.Words.bytes(Then(xs, ys), r) : Bytes()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Bytes(), Bytes(), z => Bui.U32.bytes(x, z), Bui.Words.bytes(rest, Bui.Words.bytes(ys, r)), Bui.Words.bytes(Then(rest, ys), r), then(rest, ys, r))

def both(+x: Sh.Out, +y: Sh.Out, +code: Us()) -> {Bg.Module.bytes(x, Bg.Module.bytes(y, Bui.Words.bytes(code, Nil{}))) == Bui.Words.bytes(Then(Sh.Out.words(x), Then(Sh.Out.words(y), code)), Nil{}) : Bytes()}:
  +e = {Bui.Words.bytes(code, Nil{}) : Bytes()}
  Equal.trans(Bytes(), Bg.Module.bytes(x, Bg.Module.bytes(y, e)), Bui.Words.bytes(Sh.Out.words(x), Bg.Module.bytes(y, e)), Bui.Words.bytes(Then(Sh.Out.words(x), Then(Sh.Out.words(y), code)), Nil{}), module(x, Bg.Module.bytes(y, e)),
    Equal.trans(Bytes(), Bui.Words.bytes(Sh.Out.words(x), Bg.Module.bytes(y, e)), Bui.Words.bytes(Sh.Out.words(x), Bui.Words.bytes(Then(Sh.Out.words(y), code), Nil{})), Bui.Words.bytes(Then(Sh.Out.words(x), Then(Sh.Out.words(y), code)), Nil{}),
      Equal.cong(Bytes(), Bytes(), z => Bui.Words.bytes(Sh.Out.words(x), z), Bg.Module.bytes(y, e), Bui.Words.bytes(Then(Sh.Out.words(y), code), Nil{}), Equal.trans(Bytes(), Bg.Module.bytes(y, e), Bui.Words.bytes(Sh.Out.words(y), e), Bui.Words.bytes(Then(Sh.Out.words(y), code), Nil{}), module(y, e), then(Sh.Out.words(y), code, Nil{}))),
      then(Sh.Out.words(x), Then(Sh.Out.words(y), code), Nil{})))

def front(+n: U32, +m: U32, +p: Bytes(), +ws: Us(), +e: {p == Bui.Words.bytes(ws, Nil{}) : Bytes()}) -> {Bui.U32.bytes(2, Bui.U32.bytes(n, Bui.U32.bytes(m, p))) == Bui.Words.bytes(Con{2, Con{n, Con{m, ws}}}, Nil{}) : Bytes()}:
  %Equal.sym(Bytes(), p, Bui.Words.bytes(ws, Nil{}), e) : {Bui.U32.bytes(2, Bui.U32.bytes(n, Bui.U32.bytes(m, _))) == Bui.Words.bytes(Con{2, Con{n, Con{m, ws}}}, Nil{}) : Bytes()}
  {==}

def two.of(+x: Sh.Out, +y: Sh.Out, +a: Us(), +b: Us(), +code: Us(), +ea: {Sh.Out.words(x) == a : Us()}, +eb: {Sh.Out.words(y) == b : Us()}) ->
  {Bg.Two.bytes(x, y, code) == Bui.Words.bytes(Con{2, Con{Size(a), Con{Size(b), Then(a, Then(b, code))}}}, Nil{}) : Bytes()}:
  %ea : {Bg.Two.bytes(x, y, code) == Bui.Words.bytes(Con{2, Con{Size(_), Con{Size(b), Then(_, Then(b, code))}}}, Nil{}) : Bytes()}
  %eb : {Bg.Two.bytes(x, y, code) == Bui.Words.bytes(Con{2, Con{Size(Sh.Out.words(x)), Con{Size(_), Then(Sh.Out.words(x), Then(_, code))}}}, Nil{}) : Bytes()}
  %size(x) : {Bg.Two.bytes(x, y, code) == Bui.Words.bytes(Con{2, Con{_, Con{Size(Sh.Out.words(y)), Then(Sh.Out.words(x), Then(Sh.Out.words(y), code))}}}, Nil{}) : Bytes()}
  %size(y) : {Bg.Two.bytes(x, y, code) == Bui.Words.bytes(Con{2, Con{Bg.Module.size(x), Con{_, Then(Sh.Out.words(x), Then(Sh.Out.words(y), code))}}}, Nil{}) : Bytes()}
  front(Bg.Module.size(x), Bg.Module.size(y), Bg.Module.bytes(x, Bg.Module.bytes(y, Bui.Words.bytes(code, Nil{}))), Then(Sh.Out.words(x), Then(Sh.Out.words(y), code)), both(x, y, code))

def two() -> Back.two():
  +a => +b => +code => two.of(Bg.Shader.back(a), Bg.Shader.back(b), Sh.Dispatch.words(a), Sh.Dispatch.words(b), code, words.of(a), words.of(b))
