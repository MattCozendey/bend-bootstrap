import Base

# IO through the host
# ===================
#
# How a program that is compiled to a module asks its host for an effect: with the requests of a session (README 1.3).
# It has no code of the host. In a bundle for a module this file is the one with the path "Host": the loader
# (Load/impl.bend) reads it right after Base, and there a def Host.k takes the place of Base's k. The program knows no
# other name of this file. For anyone who imports the file, it is one like any other.
#
# Bytes, from the program to the host and back:
#
#   a U32      7 bits at a time, the lowest first, and 128 more in each byte but the last one
#   a String   the code of each character, as a U32, and then 128 and 0, which are no U32
#   a Unit     nothing
#   a request  the name of the def as a String, and then its arguments
#   an answer  what the def gives
#   the end    the exit code as a U32, and then, after a Halt, its message as a String

# What a turn of a session stops at (Session/impl.bend): a request and how the program goes on, or a list of bytes. The
# labels of the constructors have no "Live." in the book
type Live is Type:
  Live.Do{req: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  Live.Nil{}
  Live.Con{b: Word(8n), r: List<&2, Word(8n)>}

# how the program goes on after an IO. It is data, since a function that a def passes on goes out in one more λ each time
# (Emit/scope.bend's Term.eta), and the last one of n IOs would go through n of them
type Live.Next<A: Type> is Type:
  Live.Next{f: A -> Live}

def Live.next(-A: Type, k: Live.Next<A>, x: A) -> Live:
  match k:
    case Live.Next{f}:
      f(x)

def Host.IO(-A: Type) -> Type:
  @-R: Type ->
  @k: Live.Next<A> ->
  Live

# Writing
# -------
#
# Each writer puts the bytes of its value before r.

def Live.low(n: Nat, m: Nat, w: Word(Nat.add(n, m))) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, Live.low(p, m, t)}

# the low byte of x
def Live.byte(x: U32) -> Word(8n):
  match x:
    case U32{w}:
      Live.low(8n, 24n, w)

def Live.if(c: Bool, yes: Unit -> List<&2, Word(8n)>, no: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

# n: at most how many bytes more
def Live.u32(n: Nat, +x: U32, +r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Live.if(U32.is_lt(x, 128), u => Con{Live.byte(x), r}, u => Con{Live.byte(U32.or(x, 128)), Live.u32(p, U32.shrn(x, 7n), r)})

def Live.string(s: String, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match s:
    case SNil{}:
      Con{Live.byte(128), Con{Live.byte(0), r}}
    case SCon{Chr{c}, t}:
      Live.u32(5n, c, Live.string(t, r))

# Reading
# -------

def Live.unit(bs: List<&2, Word(8n)>) -> Maybe<&1, Unit>:
  match bs:
    case Nil{}:
      Some{Unit{}}
    case _:
      None{}

# The turns
# ---------

def Live.of(bs: List<&2, Word(8n)>) -> Live:
  match bs:
    case Nil{}:
      Live.Nil{}
    case Con{b, r}:
      Live.Con{b, r}

def Live.exit(code: U32) -> Live:
  Live.of(Live.u32(5n, code, Nil{}))

def Live.halt(code: U32, msg: String) -> Live:
  Live.of(Live.u32(5n, code, Live.string(msg, Nil{})))

# a bad answer ends the program, and says which def got it
def Live.answer(-A: Type, name: String, a: Maybe<&1, A>, k: A -> Live) -> Live:
  match a:
    case Some{x}:
      k(x)
    case None{}:
      Live.halt(1, String.append(name, ": bad answer of the host"))

# the foreign def name on the arguments whose bytes are args. get: what an answer says
def Live.ask(-A: Type, +name: String, args: List<&2, Word(8n)>, get: List<&2, Word(8n)> -> Maybe<&1, A>) -> Host.IO(A):
  R => k => Live.Do{Live.string(name, args), r => Live.answer(A, name, get(r), x => Live.next(A, k, x))}

# The program
# -----------

# A main that is an IO becomes main.io, and the loader adds this def, which has no use for the first input:
#
#   def main() -> Live.Main:
#     i => main.io(Unit, Live.Next{x => Live.done()})

def Live.Main() -> Type:
  @i: List<&2, Word(8n)> ->
  Live

def Live.done() -> Live:
  Live.exit(0)

# Base
# ----

def Host.IO.pure(-A: Type, x: A) -> Host.IO(A):
  R => k => Live.next(A, k, x)

def Host.IO.bind(-A: Type, -B: Type, m: Host.IO(A), f: A -> Host.IO(B)) -> Host.IO(B):
  R => k => m(R, Live.Next{x => f(x, R, k)})

def Host.IO.die(-A: Type, code: U32, msg: String) -> Host.IO(A):
  R => k => Live.halt(code, msg)

def Host.IO.exit(code: U32) -> Host.IO(Unit):
  R => k => Live.exit(code)

def Host.IO.print(text: String) -> Host.IO(Unit):
  Live.ask(Unit, "IO.print", Live.string(text, Nil{}), Live.unit)
