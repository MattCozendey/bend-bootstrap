import Base
import ./check.bend as C
import ../../Cir/simulation_steps.bend as S

def pick(active: Bool, x: Word(8n)) -> Word(8n):
  match active:
    case True{}: x
    case False{}: Word.zero(8n)

def keep(tag: Word(8n)) -> Bool:
  Nat.is_eq(Word.to_nat(8n, tag), 6n)

# Tag 6 is the only token whose second byte affects the reader.
def agrees(input: List<&2, Word(8n)>, template: List<&2, Word(8n)>) -> Data:
  match input template:
    case Nil{} Nil{}: Unit
    case Con{a, Con{b, xs}} Con{+c, Con{d, ys}}:
      S.P2({a == c : Word(8n)}, S.P2({pick(keep(c), b) == pick(keep(c), d) : Word(8n)}, agrees(xs, ys)))
    case _ _: Empty

def mask(left: Bool, right: Bool) -> U32:
  match left right:
    case True{} True{}: 4294967295
    case False{} True{}: 4294902015
    case True{} False{}: 16777215
    case False{} False{}: 16711935

# Pack directly into little-endian positions without repeated shifts.
def prefix(-n: Nat, x: Word(8n), rest: Word(n)) -> Word(8n+n):
  match x:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}:
      WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, rest}}}}}}}}

def pack(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32{prefix(24n, a, prefix(16n, b, prefix(8n, c, d)))}

def check(at: U32, +a: Word(8n), b: Word(8n), +c: Word(8n), d: Word(8n)) -> C.Check:
  +m = mask(keep(a), keep(c))
  C.Check{at, m, U32.and(m, pack(a, b, c, d))}

def prepend(t: C.Check, tail: Maybe<List<&2, C.Check>>) -> Maybe<List<&2, C.Check>>:
  match tail:
    case None{}: None{}
    case Some{ts}: Some{t <> ts}

def loop(xs: List<&2, Word(8n)>, +at: U32) -> Maybe<List<&2, C.Check>>:
  match xs:
    case Nil{}: Some{Nil{}}
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      prepend(check(at, a, b, c, d), loop(rest, U32.add(at, 4)))
    case _: None{}

def plan(xs: List<&2, Word(8n)>) -> Maybe<List<&2, C.Check>>:
  loop(xs, 0)
