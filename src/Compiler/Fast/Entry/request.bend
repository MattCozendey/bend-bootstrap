import Base
import ./deploy.bend as D
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as B
import ../../impl.bend as C
import ../Session/impl.bend as Session
import ../Session/wire.bend as Wire
import ../../Machine/shared.bend as K
import ../../Cir/module_valid.bend as V
import ../../need_big.bend as N
import ./install.bend as L

def select_mode(session: Bool, +tag: Word(8n), +tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match session:
    case False{}: C.Compiler.compile(tag <> tail)
    case True{}: Session.compile(Wire.read(tail))

def mode(build: Bool, +tag: Word(8n), +tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match build:
    case True{}: D.main(tail)
    case False{}: select_mode(Sd.Byte.is_eq(tag, Sd.Byte.from_u32(255)), tag, tail)

def dispatch(+request: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match request:
    case Nil{}: C.Compiler.compile([])
    case Con{+tag, +tail}: mode(Sd.Byte.is_eq(tag, Sd.Byte.from_u32(254)), tag, tail)

# The reserved request byte is not a Book token. Once a token
# rejects, no suffix can make that Book readable again.
def failed(+xs: List<&2, Word(8n)>) ->
  {B.Book.read.go(xs, None{}) == None{} : Maybe<List<&2, B.Def>>}:
  match xs:
    case Nil{}: {==}
    case Con{_, Nil{}}: {==}
    case Con{_, Con{_, rest}}: failed(rest)

def reserved(+tail: List<&2, Word(8n)>) ->
  {B.Book.read(Sd.Byte.from_u32(255) <> tail) == None{} : Maybe<List<&2, B.Def>>}:
  match tail:
    case Nil{}: {==}
    case Con{_, rest}: failed(rest)

def eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}: {==}
    case LT{}: Empty.absurd({LT{} == EQ{} : Cmp}, N.false_ne_true(h))
    case GT{}: Empty.absurd({GT{} == EQ{} : Cmp}, N.false_ne_true(h))

def ordinary(+tag: Word(8n), +tail: List<&2, Word(8n)>,
  ok: {L.accepted(B.Book.read(tag <> tail)) == True{} : Bool}) ->
  {Sd.Byte.is_eq(tag, Sd.Byte.from_u32(255)) == False{} : Bool}:
  +x = Sd.Byte.from_u32(255)
  +e = Sd.Byte.is_eq(tag, x)
  K.bool.case(e, {e == False{} : Bool},
    yes => Empty.absurd({e == False{} : Bool}, N.false_ne_true(
      (%reserved(tail) : {L.accepted(_) == True{} : Bool}
      %V.word.cmp.eq(8n, tag, x, eq(Word.cmp(8n, tag, x), yes)) :
        {L.accepted(B.Book.read(_ <> tail)) == True{} : Bool}
      ok))),
    no => no)

def building(+tail: List<&2, Word(8n)>) ->
  {B.Book.read(Sd.Byte.from_u32(254) <> tail) == None{} : Maybe<List<&2, B.Def>>}:
  match tail:
    case Nil{}: {==}
    case Con{_, rest}: failed(rest)

def not_build(+tag: Word(8n), +tail: List<&2, Word(8n)>,
  ok: {L.accepted(B.Book.read(tag <> tail)) == True{} : Bool}) ->
  {Sd.Byte.is_eq(tag, Sd.Byte.from_u32(254)) == False{} : Bool}:
  +x = Sd.Byte.from_u32(254)
  +e = Sd.Byte.is_eq(tag, x)
  K.bool.case(e, {e == False{} : Bool},
    yes => Empty.absurd({e == False{} : Bool}, N.false_ne_true(
      (%building(tail) : {L.accepted(_) == True{} : Bool}
      %V.word.cmp.eq(8n, tag, x, eq(Word.cmp(8n, tag, x), yes)) :
        {L.accepted(B.Book.read(_ <> tail)) == True{} : Bool}
      ok))),
    no => no)

def accepted(+input: List<&2, Word(8n)>, +ok: {L.accepted(B.Book.read(input)) == True{} : Bool}) ->
  {dispatch(input) == C.Compiler.compile(input) : List<&2, Word(8n)>}:
  match input:
    case Nil{}: {==}
    case Con{+tag, +tail}:
      %Equal.sym(Bool, Sd.Byte.is_eq(tag, Sd.Byte.from_u32(254)), False{}, not_build(tag, tail, ok)) :
        {mode(_, tag, tail) == C.Compiler.compile(tag <> tail) : List<&2, Word(8n)>}
      %Equal.sym(Bool, Sd.Byte.is_eq(tag, Sd.Byte.from_u32(255)), False{}, ordinary(tag, tail, ok)) :
        {select_mode(_, tag, tail) == C.Compiler.compile(tag <> tail) : List<&2, Word(8n)>}
      {==}
