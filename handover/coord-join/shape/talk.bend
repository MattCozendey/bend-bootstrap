import Base

def Bytes() -> Data:
  List<&2, Word(8n)>

type Pulse<-S: Data> is Data:
  Pulse.reply{s: S, q: Bytes()}
  Pulse.end{s: S, o: Maybe<&2, Bytes()>}

# the type of the rest of a talk
def Rest(~A: (Bytes() -> Type) -> Type, ~S: Data, ~step: S -> Bytes() -> Pulse<S>, n: Nat, p: Pulse<S>) -> Type:
  match n p:
    case 1n+m Pulse.reply{+s, _}: A(a => Rest(~A, ~S, ~step, m, step(s)(a)))
    case 0n Pulse.reply{_, _}: Unit
    case 0n Pulse.end{_, Some{_}}: Bytes()
    case 0n Pulse.end{_, None{}}: Unit
    case 1n+_ Pulse.end{_, Some{_}}: Bytes()
    case 1n+_ Pulse.end{_, None{}}: Unit

def talk(~A: (Bytes() -> Type) -> Type, ~ask: @-f: (Bytes() -> Type) -> @q: Bytes() -> @k: (@a: Bytes() -> f(a)) -> A(f),
  ~S: Data, ~step: S -> Bytes() -> Pulse<S>, n: Nat, p: Pulse<S>) -> Rest(~A, ~S, ~step, n, p):
  match n p:
    case 1n+m Pulse.reply{+s, q}: ask(a => Rest(~A, ~S, ~step, m, step(s)(a)), q, a => talk(~A, ~ask, ~S, ~step, m, step(s)(a)))
    case 0n Pulse.reply{_, _}: Unit{}
    case 0n Pulse.end{_, Some{bs}}: bs
    case 0n Pulse.end{_, None{}}: Unit{}
    case 1n+_ Pulse.end{_, Some{bs}}: bs
    case 1n+_ Pulse.end{_, None{}}: Unit{}

def echo(s: Nat, a: Bytes()) -> Pulse<Nat>:
  match s:
    case 0n: Pulse.end{0n, Some{a}}
    case 1n+k: Pulse.reply{k, a}
