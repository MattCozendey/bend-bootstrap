import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as C
import ../laws.bend as L
import ../run_law.bend as R
import ../serve.bend as Sv
import ./laws.bend as La

# A 1 of a session is a 1 of the core
# ===================================

def Bs() -> Data:
  List<&2, Word(8n)>

def Has(z: Bs(), m: Nat, b: Word(8n)) -> Data:
  {L.Bytes.at(z, m) == Some{b} : Maybe<&2, Word(8n)>}

def no_byte(-T: Type, -m: Nat, -b: Word(8n), e: Has(Nil{}, m, b)) -> T:
  K.none.some(Word(8n), T, b, e)

# a session that says a byte says that of the core
def said(n: Nat, r: C.Reply, -m: Nat, -b: Word(8n), e: Has(R.Live.said(Sv.Live.turn(n, r)), m, b)) -> Has(L.Reply.bytes(r), m, b):
  match n r:
    case 0n r:
      no_byte(Has(L.Reply.bytes(r), m, b), m, b, e)
    case 1n+_ C.Reply{bs, _}:
      e

# and so after the commands cs
def replied(cs: List<&2, Bs()>, n: Nat, +a: Bs(), r: C.Reply, -m: Nat, -b: Word(8n), e: Has(R.Live.reply(cs, Sv.Live.turn(n, r), a), m, b)) ->
  Has(L.Reply.bytes(C.Core.run(a, L.Core.after(cs, L.Reply.core(r)))), m, b):
  match cs n r:
    case Nil{} 0n r:
      no_byte(Has(L.Reply.bytes(C.Core.run(a, L.Reply.core(r))), m, b), m, b, e)
    case Con{+q, rest} 0n r:
      no_byte(Has(L.Reply.bytes(C.Core.run(a, L.Core.after(rest, L.Reply.core(C.Core.run(q, L.Reply.core(r)))))), m, b), m, b, e)
    case Nil{} 1n+p C.Reply{_, c}:
      said(p, C.Core.run(a, c), m, b, e)
    case Con{+q, rest} 1n+p C.Reply{_, c}:
      replied(rest, p, a, C.Core.run(q, c), m, b, e)

def began(cs: List<&2, Bs()>, n: Nat, +a: Bs(), -m: Nat, -b: Word(8n), e: Has(R.Session.reply(cs, a, (i => Sv.Live.start(n, i))), m, b)) ->
  Has(L.Reply.bytes(C.Core.run(a, L.Core.after(cs, C.Core.first()))), m, b):
  match cs:
    case Nil{}:
      said(n, C.Core.run(a, C.Core.first()), m, b, e)
    case Con{+q, rest}:
      replied(rest, n, a, C.Core.run(q, C.Core.first()), m, b, e)

def session_is_right() -> R.Law.Session(Sv.Live.start):
  +n => +ds => +cs => +from => +count => +j => read => one =>
    La.found_good(ds, U32.to_nat(U32.add(from, U32.from_nat(j))),
      L.Found{cs, from, count, j, read, {==}, began(cs, n, L.Command.ask(from, count), Nat.add(12n, j), Sd.Byte.from_u32(49), one)})
