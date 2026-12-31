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

def Takes.of(ws: List<&2, U32>) -> List<&2, N.Take>:
  match ws:
    case Nil{}: Nil{}
    case Con{w, rest}: Con{N.Take{Who.of(U32.to_nat(w)), N.Live.none(), False{}, False{}}, Takes.of(rest)}

def turn(x: P(), sa: Sim, sb: Sim, ws: List<&2, U32>, places: Nat, row: T.Bytes()) -> Maybe<&2, H.Pulse<State>>:
  match x:
    case N.Both{_, _, l, h, ha, hb, _}:
      shown(N.Both.drive(~Sim, ~Sim, ~read, ~read, ~drive, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{},
        N.Live.none(), False{}, 0n, N.Both{sa, sb, l, h, ha, hb, [N.Choice{Takes.of(ws), Places.of(places), Nil{}}]}, row))

def Sim.read(bs: T.Bytes(), next: Sim -> T.Bytes() -> Maybe<&2, H.Pulse<State>>) -> Maybe<&2, H.Pulse<State>>:
  Rd.Num.read(H.Pulse<State>, bs, ends => r1 => Rd.Bytes.read(H.Pulse<State>, r1, say => r2 => Rd.Num.read(H.Pulse<State>, r2, k => r3 => Mems.read(k, r3, Nil{}, ms => r4 => next(Sim{Nat.is_eq(ends, 1n), say, ms})(r4)))))

def step(s: State, i: T.Bytes()) -> H.Pulse<State>:
  match s:
    case State{x}:
      Maybe.default(&2, H.Pulse<State>, Rd.Bytes.read(H.Pulse<State>, i, row => r1 => Rd.Num.read(H.Pulse<State>, r1, places => r2 => Rd.Names.list(H.Pulse<State>, r2, ws => r3 => Sim.read(r3, sa => r4 => Sim.read(r4, sb => _ => turn(x, sa, sb, ws, places, row)))))),
        H.Pulse.reply{State{N.Both.new(~Sim, ~Sim, none(), none(), True{}, Nil{}, 0n, 0)}, [Word.inc(8n, Word.inc(8n, Word.inc(8n, Word.zero(8n))))]})

def main(i: T.Bytes()) -> Live:
  K.talk(~Live, ~(q => k => Do{q, k}), ~State, ~step, U32.to_nat(4294967295), step(start(), i))
