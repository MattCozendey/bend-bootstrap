# One small world that has all the duties
# ======================================
#
# So the duties in facts.bend can hold together. The front end also takes the terms for the template parameters of the lemmas from
# the calls below: a proof parameter needs one real term of its type. A machine has no memory, each slice gives a reply with no bytes,
# and the table has no range.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ../raw_loop.bend as Ra
import ../../low.bend as Lo
import ./host.bend as S
import ./facts.bend as F
import ./ports.bend as P
import ./results.bend as Re
import ./collect.bend as Co
import ./views.bend as V
import ./launch.bend as L
import ./alone.bend as Al

def registry(e: Unit) -> H.Regions():
  Tr.Tree.none{}

def change(e: Unit, c: H.Change) -> Maybe<&2, Unit>:
  Some{e}

def route(e: Unit, a: Nat, b: Nat) -> Maybe<&2, R.Reach>:
  None{}

def read(x: Unit, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Some{Nil{}}

def local(e: Unit, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  None{}

def start(e: Unit, k: Nat) -> Maybe<&2, Unit>:
  Some{Unit{}}

def drive(e: Unit, k: Nat, l: H.Live, w: Bool, x: Unit, i: T.Bytes()) -> Maybe<&2, H.Pulse<Unit>>:
  Some{H.Pulse.reply{x, Nil{}}}

def publish(e: Unit, k: Nat, ps: H.Ports(), p: H.Pulse<Unit>) -> H.Response<Unit>:
  H.Response{e, H.Answer.ok{}}

def ask(e: Unit, bs: T.Bytes()) -> H.Response<Unit>:
  H.Response{e, H.Answer.yield{}}

def external(e: Unit, q: H.Request) -> H.Response<Unit>:
  H.Response{e, H.Answer.ok{}}

def Any(x: Unit) -> Data:
  Unit

def nothing(-A: Data, r: H.Range, +b: H.Backing, h: {H.Range.lookup(r, Tr.Tree.none{}) == Some{b} : Maybe<&2, H.Backing>}) -> A:
  match r:
    case H.Range{_, _, _, _}:
      K.none.some(H.Backing, A, b, h)

def unnamed(-A: Data, +o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: S.Named(Tr.Tree.none{}, o, a, n)) -> A:
  (r, (+v, eq)) = h
  nothing(A, r, H.Backing{o, v, a, n}, eq)

def sized() -> F.Start.sized(Unit, Unit, start, Any, Any):
  +e => +k => +x => fine => eq => Unit{}

def grows() -> F.Drive.sized(Unit, Unit, drive, Any):
  +e => +k => +t => +ps => +w => +x => +i => +y => +q => z => eq => Unit{}

def keeps() -> F.Drive.keeps(Unit, Unit, read, drive, Any):
  +e => +k => +t => +ps => +w => +x => +i => +y => +q => +a => +n => +bs => z => ran => safe => h => h

def holds() -> F.Table.keeps(Unit, Unit, registry, change, route, read, local, start, drive, publish, ask, external, Any):
  +e => +g => +m => fine => Unit{}

def back() -> F.Table.back(Unit, Unit, registry, change, route, read, local, start, drive, publish, ask, external, Any):
  +e => +g => +m => fine => +o => +a => +n => h => unnamed(S.Any(S.Named(registry(e), o, a, n), F.Moved.adds(Unit, Unit, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m, o, a, n)), o, a, n, h)

def private() -> F.Private.stays(Unit, Unit, registry, change, route, read, local, start, drive, publish, ask, external, Any):
  +e => +g => +m => fine => +a => +n => h => new => {==}

def names() -> F.Change.names(Unit, registry, change, Any):
  +e => +g => fine => +c => +r => +b => h => h

def clean() -> F.First.clean(Unit, registry, Any):
  +e => first => +o => +a => +n => h => unnamed(Empty, Some{o}, a, n, h)

# a coordinator that ends at once
def next(c: Unit, a: H.Answer) -> H.Action<Unit>:
  H.Action.done{a}

def uses() -> Unit:
  idle = P.read.is_idle(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  wrong = Re.wrong.is_last(~Unit, ~next, ~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  forbidden = Re.forbidden.is_last(~Unit, ~next, ~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  launched = Co.collect.is_launch(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  runs = Co.launch.runs(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  hidden = Co.results.are_hidden(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  view = V.view.stays(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Any, ~Any, ~sized, ~grows, ~keeps, ~holds, ~back)
  region = V.region.stays(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Any, ~Any, ~sized, ~grows, ~keeps, ~holds, ~back, ~private)
  range = V.range.reads(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Any, ~Any, ~sized, ~grows, ~keeps, ~holds, ~back)
  gets = L.launch.gets(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Any, ~holds, ~back, ~private, ~names)
  since = L.input.since(~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Any, ~Any, ~sized, ~grows, ~keeps, ~holds, ~back, ~private, ~Any, ~clean)
  unseen = Al.launch.is_unseen(~Unit, ~next, ~Unit, ~Unit, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external)
  Unit{}

# the statement of raw_loop.bend for this world
def guarded(l: H.Live, m: Bool, x: Unit, i: T.Bytes()) -> Maybe<&2, H.Pulse<Unit>>:
  Some{H.Pulse.reply{x, Nil{}}}

def free() -> Ra.Drive.is_free(Unit, guarded):
  +k => +t => +ps => +x => +i => safe => {==}

def restore(x: Unit, i: T.Bytes(), rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  Oc.Outcome.trap{}

def raw_statement() -> Type:
  Ra.Session.is_loop(~Unit, ~read, ~guarded, ~free, ~restore, ~Unit, ~next, ~Lo.Low<Unit>, ~Lo.Low.start(~Unit), ~Lo.Low.step(~Unit, ~next))
