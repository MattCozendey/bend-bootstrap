# trial: nest.bend's pair, whose roles say what the host of the trial gives with each turn
import Base
import ../../src/Shared/tree.bend as Tr
import ../../src/Targets/shared/proofs/reach.bend as ReachProof
import ../../src/Targets/shared/target.bend as T
import ../../src/Targets/shared/outcome.bend as Oc
import ../../src/Targets/shared/reach.bend as R
import ../../src/Targets/Pair/talk.bend as K
import ../../src/Targets/Pair/role.bend as Ro
import ../../src/Targets/Pair/read.bend as Rd
import ../../src/Targets/Pair/link.bend as L
import ../../src/Targets/Pair/nest.bend as N
import ../../src/Targets/Pair/Model/host.bend as H
import ../../src/Targets/Pair/Model/impl.bend as F

type Live is Type:
  Do{r: T.Bytes(), k: T.Bytes() -> K.After(r, Live)}

type Blk is Data:
  Blk{a: Nat, bs: T.Bytes()}

# what the role says to its next row
type Sim is Data:
  Sim{ends: Bool, say: T.Bytes(), mem: List<&2, Blk>}

def Mem.at(ms: List<&2, Blk>, +a: Nat) -> Maybe<&2, T.Bytes()>:
  match ms:
    case Nil{}: None{}
    case Con{Blk{b, bs}, rest}: Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_eq(a, b), Some{bs}, Mem.at(rest, a))

def read(x: Sim, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Sim{_, _, ms}: Mem.at(ms, a)

def drive(live: H.Live, mapped: Bool, f: Nat, x: Sim, row: T.Bytes()) -> Maybe<&2, H.Pulse<Sim>>:
  match x:
    case Sim{False{}, +say, ms}: Some{H.Pulse.reply{Sim{False{}, say, ms}, say}}
    case Sim{True{}, +say, ms}: Some{H.Pulse.end{Sim{True{}, say, ms}, Oc.Outcome.halt{Nil{}, say}}}

def P() -> Data:
  N.Both<Sim, Sim>

type State is Data:
  State{x: P()}

def none() -> Sim:
  Sim{False{}, Nil{}, Nil{}}

def start() -> State:
  State{N.Both.new(~Sim, ~Sim, none(), none(), True{}, Nil{}, U32.to_nat(16777216), 65536)}

def Mems.read(n: Nat, bs: T.Bytes(), rev: List<&2, Blk>, next: List<&2, Blk> -> T.Bytes() -> Maybe<&2, H.Pulse<State>>) -> Maybe<&2, H.Pulse<State>>:
  match n:
    case 0n: next(rev)(bs)
    case 1n+m: Rd.Num.read(H.Pulse<State>, bs, a => r => Rd.Bytes.read(H.Pulse<State>, r, b => s => Mems.read(m, s, Con{Blk{a, b}, rev}, next)))

def Places.of(n: Nat) -> List<&2, L.Who>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{L.Who.two{}, Places.of(m)}

def Who.of(n: Nat) -> L.Who:
  match n:
    case 0n: L.Who.one{}
    case _: L.Who.two{}

def Act.num(a: L.Acting) -> Nat:
  match a:
    case L.Acting{_, L.Act.take{L.Who.one{}}}: 0n
    case L.Acting{_, L.Act.take{_}}: 1n
    case L.Acting{_, L.Act.wake{_}}: 2n
    case L.Acting{_, L.Act.idle{}}: 3n

def Held.row(x: N.Held) -> T.Bytes():
  match x:
    case N.Held{_, row}: row

def Bool.num(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

# kind, runs one, runs two, act one, act two, dead two, row one, row two, tell
def show(+x: P(), kind: Nat, tell: T.Bytes()) -> T.Bytes():
  match x:
    case N.Both{_, _, +l, _, ha, hb, _}:
      F.Field.put(kind, F.Field.put(Bool.num(L.Side.runs(L.Link.side(l, L.Who.one{}))), F.Field.put(Bool.num(L.Side.runs(L.Link.side(l, L.Who.two{}))),
        F.Field.put(Act.num(L.Link.act(l, L.Who.one{})), F.Field.put(Act.num(L.Link.act(l, L.Who.two{})), F.Field.put(Bool.num(L.Side.is_dead(L.Link.side(l, L.Who.two{}))),
          Ro.Bytes.put(Held.row(ha), Ro.Bytes.put(Held.row(hb), Ro.Bytes.put(tell, Nil{})))))))))

def shown(p: Maybe<&2, H.Pulse<P()>>) -> Maybe<&2, H.Pulse<State>>:
  match p:
    case None{}: None{}
    case Some{H.Pulse.reply{+x, bs}}: Some{H.Pulse.reply{State{x}, show(x, 0n, bs)}}
    case Some{H.Pulse.end{+x, Oc.Outcome.halt{_, bs}}}: Some{H.Pulse.reply{State{x}, show(x, 1n, bs)}}
    case Some{H.Pulse.end{+x, _}}: Some{H.Pulse.reply{State{x}, show(x, 2n, Nil{})}}

type One is Data:
  One{who: Nat, places: Nat, sim: Sim}

def with_sim(x: P(), s: Sim, l: L.Link) -> P():
  match x:
    case N.Both{_, _, _, h, ha, hb, cs}:
      +t = s
      N.Both{t, t, l, h, ha, hb, cs}

type Got is Data:
  Got.on{x: P()}
  Got.ends{x: P(), say: T.Bytes()}
  Got.bad{}

def told(t: Maybe<&2, Ro.Tell>, x: P(), +s: Sim, w: L.Who) -> Got:
  match t:
    case Some{t}: Got.on{N.Both.told(~Sim, ~Sim, ~Sim, ~read, t, s, x, w)}
    case None{}: Got.bad{}

def takes(w: L.Who, +l: L.Link, +x: P(), s: Sim, places: Nat) -> Got:
  match w s:
    case L.Who.one{} Sim{True{}, say, _}: Got.ends{x, say}
    case L.Who.two{} Sim{True{}, _, _}: Got.on{N.Both.with_link(~Sim, ~Sim, x, L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}))}
    case L.Who.out{} Sim{True{}, _, _}: Got.bad{}
    case +v Sim{False{}, +say, ms}:
      +t: Sim = Sim{False{}, say, ms}
      told(Rd.Tell.read(say), N.Both.with_link(~Sim, ~Sim, x, L.Link.with_places(L.Link.taken(l, v), Places.of(places))), t, v)

def acts(a: L.Acting, x: P(), s: Sim, places: Nat) -> Got:
  match a:
    case L.Acting{l, L.Act.take{w}}: takes(w, l, x, s, places)
    case L.Acting{l, L.Act.wake{c}}: Got.on{N.Both.with_link(~Sim, ~Sim, x, L.Link.wake(l, c))}
    case L.Acting{l, L.Act.idle{}}: Got.on{N.Both.with_link(~Sim, ~Sim, x, l)}

def all(os: List<&2, One>, g: Got) -> Maybe<&2, H.Pulse<P()>>:
  match os g:
    case _ Got.bad{}: None{}
    case _ Got.ends{x, say}: Some{H.Pulse.end{x, Oc.Outcome.halt{Nil{}, say}}}
    case Nil{} Got.on{+x}: N.Both.say(~Sim, ~Sim, x, Nil{}, False{})
    case Con{One{w, places, s}, rest} Got.on{+x}: all(rest, acts(L.Link.act(N.Both.link(~Sim, ~Sim, x), Who.of(w)), x, s, places))

def turn(+x: P(), os: List<&2, One>, row: Maybe<&2, Rd.Says()>) -> Maybe<&2, H.Pulse<State>>:
  match row:
    case Some{ss}: shown(all(os, Got.on{N.Row.heard(~Sim, ~Sim, N.Says.name(~T.Bytes(), ~Ro.size, ss, N.Says{N.Both.heap(~Sim, ~Sim, x), Nil{}}), x, Nil{}, Nil{})}))
    case None{}: None{}

def Ones.read(n: Nat, bs: T.Bytes(), rev: List<&2, One>, next: List<&2, One> -> T.Bytes() -> Maybe<&2, H.Pulse<State>>) -> Maybe<&2, H.Pulse<State>>:
  match n:
    case 0n: next(List.reverse(&2, One, rev))(bs)
    case 1n+m: Rd.Num.read(H.Pulse<State>, bs, w => r1 => Rd.Num.read(H.Pulse<State>, r1, places => r2 => Rd.Num.read(H.Pulse<State>, r2, ends => r3 => Rd.Bytes.read(H.Pulse<State>, r3, say => r4 => Rd.Num.read(H.Pulse<State>, r4, k => r5 =>
      Mems.read(k, r5, Nil{}, ms => r6 => Ones.read(m, r6, Con{One{w, places, Sim{Nat.is_eq(ends, 1n), say, ms}}, rev}, next)))))))

def step(s: State, i: T.Bytes()) -> H.Pulse<State>:
  match s:
    case State{x}:
      Maybe.default(&2, H.Pulse<State>, Rd.Bytes.read(H.Pulse<State>, i, row => r1 => Rd.Num.read(H.Pulse<State>, r1, n => r2 => Ones.read(n, r2, Nil{}, os => _ => turn(x, os, Rd.Says.all(row))))),
        H.Pulse.reply{State{N.Both.new(~Sim, ~Sim, none(), none(), True{}, Nil{}, 0n, 0)}, [Word.inc(8n, Word.inc(8n, Word.inc(8n, Word.zero(8n))))]})

def main(i: T.Bytes()) -> Live:
  K.talk(~Live, ~(q => k => Do{q, k}), ~State, ~step, U32.to_nat(4294967295), step(start(), i))
