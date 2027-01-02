import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/decode.bend as De
import ../../../../Spirv/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/words.bend as W
import ../../Shader/proofs/shader.bend as Ss
import ../impl.bend as Ma
import ./checks.bend as Ck

# The machine is one known module: the solver reads it and checks it itself
# =========================================================================

def Name() -> List<&2, U32>:
  [1852399981, 0]

def Out.n(o: Sh.Out) -> U32:
  match o:
    case Sh.Out{n, _}:
      n

def Out.ins(o: Sh.Out) -> List<&2, Sh.Ins>:
  match o:
    case Sh.Out{_, ins}:
      ins

def Code() -> List<&2, Sh.Ins>:
  Out.ins(Sh.Shader.out(Ma.Machine.shader()))

def Raws() -> List<&2, De.Raw>:
  W.Read(Code(), Nil{})

def Module(+n: Nat) -> Sx.Module:
  Tt.Shader.module(n, Ma.Machine.shader())

# a lane with no wait takes as many steps
def Single() -> Nat:
  28n+Nat.add(28n, Ss.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n))

def Few(+n: Nat) -> Bool:
  Bool.and(Nat.is_le(Single(), n), Nat.is_le(n, Q.times2(15n, 1n)))

def Fine(o: Sh.Out) -> Bool:
  match o:
    case Sh.Out{n, +ins}:
      Bool.and(U32.is_eq(n, 2722), Bool.and(W.Ok(ins), Few(5n+W.Len(ins, 0n))))

type Made is Data:
  Made{module: Maybe<&2, Sx.Module>, is_valid: Bool}

def Made.module(m: Made) -> Maybe<&2, Sx.Module>:
  match m:
    case Made{a, _}:
      a

def Made.is_valid(m: Made) -> Bool:
  match m:
    case Made{_, b}:
      b

def Decoded(+rs: List<&2, De.Raw>, +n: Nat) -> Maybe<&2, Sx.Module>:
  Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}, Some{De.Env.new()}, Nil{}), h => De.Head.module(h, n, Name()))

# two facts by computation alone: one of the words, and one of the module that they say
def fine() -> {Fine(Sh.Shader.out(Ma.Machine.shader())) == True{} : Bool}:
  {==}

def made(+n: Nat) -> {Made{Decoded(Raws(), n), Va.Module.check(Raws(), 66816, 2722, Module(n))} == Made{Some{Module(n)}, True{}} : Made}:
  {==}

def Words(+n: U32, +ins: List<&2, Sh.Ins>) -> List<&2, U32>:
  Con{119734787, Con{66816, Con{0, Con{n, Con{0, Sh.Ins.words(ins, Nil{})}}}}}

def words.open(o: Sh.Out) -> {Sh.Out.words(o) == Words(Out.n(o), Out.ins(o)) : List<&2, U32>}:
  match o:
    case Sh.Out{+n, +ins}:
      {==}

def fine.n(o: Sh.Out, h: {Fine(o) == True{} : Bool}) -> {Out.n(o) == 2722 : U32}:
  match o:
    case Sh.Out{+n, +ins}:
      U.u32.eq(n, 2722, K.and.l(U32.is_eq(n, 2722), Bool.and(W.Ok(ins), Few(5n+W.Len(ins, 0n))), h))

def fine.more(o: Sh.Out, h: {Fine(o) == True{} : Bool}) -> {Bool.and(W.Ok(Out.ins(o)), Few(5n+W.Len(Out.ins(o), 0n))) == True{} : Bool}:
  match o:
    case Sh.Out{+n, +ins}:
      K.and.r(U32.is_eq(n, 2722), Bool.and(W.Ok(ins), Few(5n+W.Len(ins, 0n))), h)

def ok() -> {W.Ok(Code()) == True{} : Bool}:
  K.and.l(W.Ok(Code()), Few(5n+W.Len(Code(), 0n)), fine.more(Sh.Shader.out(Ma.Machine.shader()), fine()))

def words() -> {Ma.Machine.words() == Words(2722, Code()) : List<&2, U32>}:
  %fine.n(Sh.Shader.out(Ma.Machine.shader()), fine()) : {Ma.Machine.words() == Words(_, Code()) : List<&2, U32>}
  words.open(Sh.Shader.out(Ma.Machine.shader()))

def few() -> {Few(List.length(&2, U32, Ma.Machine.words())) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, Ma.Machine.words(), Words(2722, Code()), words()) : {Few(List.length(&2, U32, _)) == True{} : Bool}
  %Equal.sym(Nat, List.length(&2, U32, Sh.Ins.words(Code(), Nil{})), W.Len(Code(), 0n), W.len(Code(), Nil{})) : {Few(5n+_) == True{} : Bool}
  K.and.r(W.Ok(Code()), Few(5n+W.Len(Code(), 0n)), fine.more(Sh.Shader.out(Ma.Machine.shader()), fine()))

# The machine has more words than such a lane takes steps, and few enough for 32 bits
def single() -> Li.Le(Single(), List.length(&2, U32, Ma.Machine.words())):
  K.and.l(Nat.is_le(Single(), List.length(&2, U32, Ma.Machine.words())), Nat.is_le(List.length(&2, U32, Ma.Machine.words()), Q.times2(15n, 1n)), few())

def most() -> Li.Le(List.length(&2, U32, Ma.Machine.words()), Q.times2(15n, 1n)):
  K.and.r(Nat.is_le(Single(), List.length(&2, U32, Ma.Machine.words())), Nat.is_le(List.length(&2, U32, Ma.Machine.words()), Q.times2(15n, 1n)), few())

def decode.of(+ins: List<&2, Sh.Ins>, +m: Sx.Module, h: {W.Ok(ins) == True{} : Bool}, e: {Decoded(W.Read(ins, Nil{}), List.length(&2, U32, Words(2722, ins))) == Some{m} : Maybe<&2, Sx.Module>}) ->
  {De.Module.decode(Words(2722, ins), Name()) == Some{m} : Maybe<&2, Sx.Module>}:
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Module.raws(Sh.Ins.words(ins, Nil{})), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, W.Read(ins, Nil{})}}, W.raws(ins, h)) :
    {Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, _, rs => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs, Some{De.Env.new()}, Nil{}), h1 => De.Head.module(h1, List.length(&2, U32, Words(2722, ins)), Name()))) == Some{m} : Maybe<&2, Sx.Module>}
  e

def decoded() -> {De.Module.decode(Words(2722, Code()), Name()) == Some{Module(List.length(&2, U32, Words(2722, Code())))} : Maybe<&2, Sx.Module>}:
  +n = List.length(&2, U32, Words(2722, Code()))
  decode.of(Code(), Module(n), ok(), Equal.cong(Made, Maybe<&2, Sx.Module>, m => Made.module(m), Made{Decoded(Raws(), n), Va.Module.check(Raws(), 66816, 2722, Module(n))}, Made{Some{Module(n)}, True{}}, made(n)))

# The reader gives the module of the shader
def tree() -> {De.Module.decode(Ma.Machine.words(), Name()) == Some{Module(List.length(&2, U32, Ma.Machine.words()))} : Maybe<&2, Sx.Module>}:
  %Equal.sym(List<&2, U32>, Ma.Machine.words(), Words(2722, Code()), words()) : {De.Module.decode(_, Name()) == Some{Module(List.length(&2, U32, _))} : Maybe<&2, Sx.Module>}
  decoded()

def valid.of(+ins: List<&2, Sh.Ins>, +m: Sx.Module, h: {W.Ok(ins) == True{} : Bool}, hd: {De.Module.decode(Words(2722, ins), Name()) == Some{m} : Maybe<&2, Sx.Module>},
  hc: {Va.Module.check(W.Read(ins, Nil{}), 66816, 2722, m) == True{} : Bool}) ->
  {Va.Module.is_valid(Words(2722, ins), Name()) == True{} : Bool}:
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Module.raws(Sh.Ins.words(ins, Nil{})), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, W.Read(ins, Nil{})}}, W.raws(ins, h)) :
    {Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, _, rs => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs), 66816, 2722, x), De.Module.decode(Words(2722, ins), Name())))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Module>, De.Module.decode(Words(2722, ins), Name()), Some{m}, hd) :
    {Va.Maybe.holds(Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(W.Read(ins, Nil{}), 66816, 2722, x), _)) == True{} : Bool}
  hc

# The words of the machine are a valid SPIR-V module
def valid() -> {Va.Module.is_valid(Ma.Machine.words(), Name()) == True{} : Bool}:
  +n = List.length(&2, U32, Words(2722, Code()))
  %Equal.sym(List<&2, U32>, Ma.Machine.words(), Words(2722, Code()), words()) : {Va.Module.is_valid(_, Name()) == True{} : Bool}
  valid.of(Code(), Module(n), ok(), decoded(), Equal.cong(Made, Bool, m => Made.is_valid(m), Made{Decoded(Raws(), n), Va.Module.check(Raws(), 66816, 2722, Module(n))}, Made{Some{Module(n)}, True{}}, made(n)))
