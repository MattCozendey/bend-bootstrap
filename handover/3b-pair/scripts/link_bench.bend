import Base
import ../../../src/Targets/shared/target.bend as T
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/shared/reach.bend as R
import ../../../src/Shared/shared.bend as Sd
import ../../../src/Shared/tree.bend as Tr
import ../../../src/Targets/Pair/Model/host.bend as H
import ../../../src/Targets/Pair/role.bend as Ro
import ../../../src/Targets/Pair/read.bend as Rd
import ../../../src/Targets/Pair/link.bend as L
import ../../../src/Targets/Pair/nest.bend as Ne

# input: mode, then n as three bytes. 0: only the role's own work (messages written and read). 1: n offers in one message, all n values in one step, main waits for three
def byte(+b: Word(8n)) -> Nat:
  U32.to_nat(Sd.Byte.to_u32(b))

def by(n: Nat) -> T.Bytes():
  [Sd.Word.from_nat(8n, n)]

type Toy is Data:
  Toy{is_main: Bool, step: Nat, n: Nat, seen: U32, sum: U32}

def Toy.read(x: Toy, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Some{by(1n)}

def forks(n: Nat, +i: U32) -> List<&2, Ro.Note>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Ro.Note.fork{None{}, i, i}, forks(m, U32.inc(i))}

def blks(n: Nat, +i: U32) -> List<&2, Ro.Entry>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Ro.Entry.block{Ro.Spot{1n, 1n}, i, Nil{}}, blks(m, U32.inc(i))}

type Got is Data:
  Got{notes: List<&2, Ro.Note>, es: List<&2, Ro.Entry>, k: U32, sum: U32}

def row(ss: List<&2, Ro.Say<T.Bytes()>>, g: Got) -> Got:
  match ss g:
    case Nil{} x: x
    case Con{Ro.Say.submit{+t, _}, rest} Got{ns, es, +k, sum}: row(rest, Got{Con{Ro.Note.ready{t, k}, ns}, Con{Ro.Entry.block{Ro.Spot{1n, 1n}, k, Nil{}}, es}, U32.inc(k), U32.add(sum, t)})
    case Con{Ro.Say.value{+t, _}, rest} Got{ns, es, k, sum}: row(rest, Got{ns, es, U32.inc(k), U32.add(sum, t)})
    case Con{_, rest} x: row(rest, x)

def Got.of(ss: Maybe<&2, List<&2, Ro.Say<T.Bytes()>>>) -> Got:
  row(Maybe.default(&2, List<&2, Ro.Say<T.Bytes()>>, ss, Nil{}), Got{Nil{}, Nil{}, 0, 0})

def Toy.go(x: Toy, g: Got) -> Maybe<&2, H.Pulse<Toy>>:
  match x g:
    case Toy{True{}, 0n, +n, _, _} _: Some{H.Pulse.reply{Toy{True{}, 1n, n, 0, 0}, Ro.Tell.bytes(Ro.Tell{blks(n, 0), forks(n, 0), Ro.Last.wait{[1, 3, 5]}})}}
    case Toy{True{}, 1n+m, n, _, _} Got{_, _, k, sum}: Some{H.Pulse.end{Toy{True{}, m, n, k, sum}, Oc.Outcome.halt{Nil{}, Nil{}}}}
    case Toy{False{}, s, n, _, _} Got{ns, es, k, sum}: Some{H.Pulse.reply{Toy{False{}, 1n+s, n, k, sum}, Ro.Tell.bytes(Ro.Tell{es, ns, Ro.Last.go{}})}}

def Toy.drive(live: H.Live, mapped: Bool, f: Nat, x: Toy, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Toy>>:
  Toy.go(x, Got.of(Rd.Says.all(bs)))

def Two() -> Data:
  Ne.Both<Toy, Toy>

def drive(x: Two(), ss: List<&2, Ro.Say<T.Bytes()>>) -> Maybe<&2, H.Pulse<Two()>>:
  Ne.Both.drive(~Toy, ~Toy, ~Toy.read, ~Toy.read, ~Toy.drive, ~Toy.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss))

def places(n: Nat) -> List<&2, L.Who>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{L.Who.two{}, places(m)}

def ch(w: L.Who, ps: List<&2, L.Who>) -> Ne.Choice:
  Ne.Choice{w, Ne.Live.none(), False{}, ps, Nil{}, False{}}

def answer(x: Two(), steps: Nat) -> T.Bytes():
  match x:
    case Ne.Both{Toy{_, _, _, +k, +sum}, _, _, _, _, _, _}:
      [Sd.Word.from_nat(8n, steps), Sd.Byte.from_u32(k), Sd.Byte.from_u32(U32.shrn(k, 8n)), Sd.Byte.from_u32(sum), Sd.Byte.from_u32(U32.shrn(sum, 8n)), Sd.Byte.from_u32(U32.shrn(sum, 16n))]

def then(p: Maybe<&2, H.Pulse<Two()>>, steps: Nat, next: Two() -> T.Bytes()) -> T.Bytes():
  match p:
    case Some{H.Pulse.reply{x, _}}: next(x)
    case Some{H.Pulse.end{x, _}}: answer(x, steps)
    case None{}: Nil{}

def go(n: Nat, +steps: Nat, ss: List<&2, Ro.Say<T.Bytes()>>, x: Two()) -> T.Bytes():
  match n:
    case 0n: Nil{}
    case 1n+m: then(drive(x, ss), 1n+steps, y => go(m, 1n+steps, Nil{}, y))

# the same messages, written and read, without a link
def roles.of(w: Maybe<&2, H.Pulse<Toy>>) -> T.Bytes():
  match w:
    case Some{H.Pulse.reply{_, bs}}: bs
    case _: Nil{}

def Tell.count(w: Maybe<&2, Ro.Tell>) -> U32:
  match w:
    case Some{Ro.Tell{es, ns, _}}: U32.from_nat(Nat.add(List.length(&2, Ro.Entry, es), List.length(&2, Ro.Note, ns)))
    case None{}: 0

def roles(+n: Nat) -> T.Bytes():
  +k = Tell.count(Rd.Tell.read(roles.of(Toy.go(Toy{True{}, 0n, n, 0, 0}, Got{Nil{}, Nil{}, 0, 0}))))
  [Sd.Byte.from_u32(k), Sd.Byte.from_u32(U32.shrn(k, 8n))]

# A tree of n blocks behind one key, the block k has the children 2k and 2k + 1. In the next step the key gets another block, so the whole tree goes
type Big is Data:
  Big{step: Nat, n: Nat}

def Big.read(x: Big, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Some{by(1n)}

def kid(is_in: Bool, k: U32, rest: L.Us()) -> L.Us():
  match is_in:
    case True{}: Con{k, rest}
    case False{}: rest

# the keys k to 1, children first
def tree(k: Nat, +n: U32, +at: U32) -> List<&2, Ro.Entry>:
  match k:
    case 0n: Nil{}
    case 1n+m:
      +l = U32.add(at, at)
      Con{Ro.Entry.block{Ro.Spot{1n, 1n}, at, kid(U32.is_le(l, n), l, kid(U32.is_le(U32.inc(l), n), U32.inc(l), Nil{}))}, tree(m, n, U32.sub(at, 1))}

def retires(k: Nat, +at: U32) -> List<&2, Ro.Entry>:
  match k:
    case 0n: Nil{}
    case 1n+m: Con{Ro.Entry.retire{at}, retires(m, U32.inc(at))}

def Big.tell(s: Nat, +n: Nat) -> Ro.Tell:
  match s:
    case 0n: Ro.Tell{List.append(&2, Ro.Entry, tree(n, U32.from_nat(n), U32.from_nat(n)), retires(Nat.sub(n, 1n), 2)), Nil{}, Ro.Last.go{}}
    case 1n: Ro.Tell{[Ro.Entry.block{Ro.Spot{1n, 1n}, 1, Nil{}}], Nil{}, Ro.Last.go{}}
    case _: Ro.Tell{Nil{}, Nil{}, Ro.Last.go{}}

def Big.drive(live: H.Live, mapped: Bool, f: Nat, x: Big, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Big>>:
  match x:
    case Big{+s, +n}: Some{H.Pulse.reply{Big{1n+s, n}, Ro.Tell.bytes(Big.tell(s, n))}}

def Bigs() -> Data:
  Ne.Both<Big, Big>

def left(x: Bigs()) -> T.Bytes():
  match x:
    case Ne.Both{_, _, l, _, _, _, _}:
      +k = U32.from_nat(List.length(&2, U32, Tr.Tree.keys(~L.Shape, L.Link.shapes(l))))
      [Sd.Byte.from_u32(k), Sd.Byte.from_u32(U32.shrn(k, 8n)), Sd.Byte.from_u32(U32.shrn(k, 16n))]

def bigs.then(p: Maybe<&2, H.Pulse<Bigs()>>, next: Bigs() -> T.Bytes()) -> T.Bytes():
  match p:
    case Some{H.Pulse.reply{x, _}}: next(x)
    case _: Nil{}

def bigs(steps: Nat, ss: List<&2, Ro.Say<T.Bytes()>>, x: Bigs()) -> T.Bytes():
  match steps:
    case 0n: left(x)
    case 1n+m: bigs.then(Ne.Both.drive(~Big, ~Big, ~Big.read, ~Big.read, ~Big.drive, ~Big.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
      Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss)), y => bigs(m, Nil{}, y))

def ones(n: Nat) -> List<&2, Ne.Choice>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{ch(L.Who.one{}, Nil{}), ones(m)}

def big(+steps: Nat, n: Nat, cap: Nat) -> T.Bytes():
  bigs(steps, [Ro.Say.begin{by(1n)}], Ne.Both.new(~Big, ~Big, Big{0n, n}, Big{0n, 0n}, True{}, ones(steps), cap, 4294967295))

def run(mode: Nat, +n: Nat, steps: Nat) -> T.Bytes():
  match mode:
    case 0n: roles(n)
    case 1n: go(9n, 0n, [Ro.Say.begin{by(1n)}], Ne.Both.new(~Toy, ~Toy, Toy{True{}, 0n, n, 0, 0}, Toy{False{}, 0n, n, 0, 0}, True{}, [ch(L.Who.one{}, Nil{}), ch(L.Who.one{}, places(n)), ch(L.Who.two{}, Nil{})], 99999999n, 4294967295))
    case 2n: big(steps, n, 1000n)
    case _: big(steps, n, 99999999n)

def main(+i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Con{m, Con{a, Con{b, Con{c, Con{d, _}}}}}: run(byte(m), Nat.add(byte(a), Nat.mul(256n, Nat.add(byte(b), Nat.mul(256n, byte(c))))), byte(d))
    case _: Nil{}
