# The one state from which the loop, the tables of low and the raw host are computed
# ==================================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/tree_nat_map.bend as Tm
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/bind.bend as Bi
import ../Model/raw_loop.bend as Rl
import ../control.bend as Ct
import ../storage.bend as M
import ../low.bend as Lo
import ./low_ops.bend as Op

# a private range, at its address: its handle and its bytes
type Priv is Data:
  Priv{h: Nat, bs: T.Bytes()}

# a handle: its bytes and its address
type Hold is Data:
  Hold{bs: T.Bytes(), at: Nat}

# over: whether the raw host knows the slot
type Cell<-X: Data> is Data:
  Cell.idle{x: X}
  Cell.runs{x: X, p: H.Pulse<X>}
  Cell.ended{x: X}
  Cell.gone{over: Bool}

# what a session never changes
type Fix<-X: Data> is Data:
  Fix{roles: Tr.Tree<Maybe<&2, X>>, x: X, i: T.Bytes(), rs: List<&2, T.Bytes()>, ls: Ct.Links()}

type Core<-X: Data> is Data:
  Core{table: Ct.Table, privs: Tr.Tree<Maybe<&2, Priv>>, holds: Tr.Tree<Maybe<&2, Hold>>, cells: Tr.Tree<Maybe<&2, Cell<X>>>, actors: Tr.Tree<Maybe<&2, H.Actor<X>>>, raws: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>,
    marks: Tr.Tree<Maybe<&2, Nat>>, top: Nat, asked: List<&2, T.Bytes()>, row: List<&2, Raw.Raw.Seen>}

def Priv.handle(p: Priv) -> Nat:
  match p:
    case Priv{h, _}: h

def Priv.bytes(p: Priv) -> T.Bytes():
  match p:
    case Priv{_, bs}: bs

def Hold.bytes(p: Hold) -> T.Bytes():
  match p:
    case Hold{bs, _}: bs

def Cell.port(~X: Data, c: Cell<X>) -> H.Port:
  match c:
    case Cell.idle{_}: H.Port.idle{0n}
    case Cell.runs{_, _}: H.Port.running{Nil{}}
    case Cell.ended{_}: H.Port.idle{0n}
    case Cell.gone{_}: H.Port.idle{0n}

def Cell.slot(~X: Data, c: Cell<X>) -> Lo.Slot:
  match c:
    case Cell.idle{_}: Lo.Slot.idle{}
    case Cell.runs{_, _}: Lo.Slot.runs{}
    case Cell.ended{_}: Lo.Slot.ended{}
    case Cell.gone{_}: Lo.Slot.gone{}

def Cell.actor(-X: Data, c: Cell<X>) -> Maybe<&2, H.Actor<X>>:
  match c:
    case Cell.idle{x}: Some{H.Actor{x, None{}}}
    case Cell.runs{x, p}: Some{H.Actor{x, Some{p}}}
    case Cell.ended{x}: Some{H.Actor.ended{x}}
    case Cell.gone{_}: None{}

def Cell.raw(-X: Data, c: Cell<X>) -> Maybe<&2, Raw.Raw.Slot<X>>:
  match c:
    case Cell.idle{x}: Some{Raw.Raw.Slot.idle{x}}
    case Cell.runs{_, p}: Some{Raw.Raw.Slot.busy{p}}
    case Cell.ended{_}: Some{Raw.Raw.Slot.over{}}
    case Cell.gone{True{}}: Some{Raw.Raw.Slot.over{}}
    case Cell.gone{False{}}: None{}

# The three states
# ----------------

def mem.of(ps: Tr.Tree<Maybe<&2, Priv>>) -> Tr.Tree<Maybe<&2, T.Bytes()>>:
  Tm.Img(~Priv, ~T.Bytes(), ~Priv.bytes, ps)

def held.of(ps: Tr.Tree<Maybe<&2, Priv>>) -> Tr.Tree<Maybe<&2, Nat>>:
  Tm.Img(~Priv, ~Nat, ~Priv.handle, ps)

def bytes.of(hs: Tr.Tree<Maybe<&2, Hold>>) -> Tr.Tree<Maybe<&2, T.Bytes()>>:
  Tm.Img(~Hold, ~T.Bytes(), ~Hold.bytes, hs)

def ports.of(~X: Data, cs: Tr.Tree<Maybe<&2, Cell<X>>>) -> H.Ports():
  Tm.Img(~Cell<X>, ~H.Port, ~Cell.port(~X), cs)

def slots.of(~X: Data, cs: Tr.Tree<Maybe<&2, Cell<X>>>) -> Tr.Tree<Maybe<&2, Lo.Slot>>:
  Tm.Img(~Cell<X>, ~Lo.Slot, ~Cell.slot(~X), cs)

def plan.of(-X: Data, f: Fix<X>) -> Raw.Raw.Plan<X>:
  match f:
    case Fix{roles, x, i, rs, _}: Raw.Raw.Plan{roles, x, i, rs}

def env.of(~X: Data, f: Fix<X>, k: Core<X>) -> Bi.E(~X):
  match f k:
    case Fix{roles, x, i, +rs, +ls} Core{table, ps, _, _, _, _, _, _, +asked, row}:
      M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, mem.of(ps)}, List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), asked}

def loop.of(~X: Data, f: Fix<X>, +k: Core<X>) -> H.Host<Bi.E(~X), X>:
  match f k:
    case +g Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      H.Host{env.of(~X, g, Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), ports.of(~X, cs), as}

def tabs.of(~X: Data, f: Fix<X>, k: Core<X>, ops: List<&2, Nat>) -> Lo.Tabs:
  match f k:
    case Fix{_, _, i, _, +ls} Core{table, ps, _, cs, _, _, marks, top, _, _}:
      Lo.Tabs{table, held.of(ps), slots.of(~X, cs), marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), ops}

# input: of the next run, so far
def raw.with(-X: Data, k: Core<X>, input: T.Bytes(), out: List<&2, Nat>) -> Raw.Raw.Host<X>:
  match k:
    case Core{_, _, hs, _, _, ss, _, top, asked, row}: Raw.Raw.Host{ss, bytes.of(hs), top, input, asked, row, out}

def raw.of(-X: Data, k: Core<X>) -> Raw.Raw.Host<X>:
  raw.with(X, k, Nil{}, Nil{})

# The invariant
# -------------

# the bytes of a private range are those of its handle, and no other range has this handle, but for the input
def PrivOk(+i: T.Bytes(), +holds: Tr.Tree<Maybe<&2, Hold>>, +top: Nat, +a: Nat, v: Priv) -> Data:
  match v:
    case Priv{0n, +bs}: {bs == i : T.Bytes()}
    case Priv{1n+(+h), +bs}: K.P2({Nat.is_lt(1n+h, top) == True{} : Bool}, {Tn.Tree.nat.get(~Hold, holds, 1n+h) == Some{Hold{bs, a}} : Maybe<&2, Hold>})

def CellOk(~X: Data, +actors: Tr.Tree<Maybe<&2, H.Actor<X>>>, +raws: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +k: Nat, +c: Cell<X>) -> Data:
  K.P2({Tn.Tree.nat.get(~H.Actor<X>, actors, k) == Cell.actor(X, c) : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, raws, k) == Cell.raw(X, c) : Maybe<&2, Raw.Raw.Slot<X>>})

# neither the raw host nor the loop has a slot that the tables do not have
def Cover(~X: Data, ~V: Data, +cells: Tr.Tree<Maybe<&2, Cell<X>>>, +k: Nat, s: V) -> Data:
  {Maybe.is_some(&2, Cell<X>, Tn.Tree.nat.get(~Cell<X>, cells, k)) == True{} : Bool}

def Free(-k: Nat, b: H.Backing) -> Data:
  match b:
    case H.Backing{+o, _, _, _}: {o == None{} : Maybe<&2, Nat>}

type Fine<-Privs: Data, -Input: Data, -Top: Data, -Cells: Data, -Covers: Data, -Actors: Data, -Frees: Data> is Data:
  Fine{privs: Privs, input: Input, top: Top, cells: Cells, covers: Covers, actors: Actors, frees: Frees}

def Ok(~X: Data, f: Fix<X>, k: Core<X>) -> Data:
  match f k:
    case Fix{_, _, +i, _, _} Core{+table, +ps, +hs, +cs, +as, +ss, _, +top, _, _}:
      Fine<Ta.All(Priv, ps, PrivOk(i, hs, top)), {Tn.Tree.nat.get(~Hold, hs, 0n) == Some{Hold{i, 0n}} : Maybe<&2, Hold>}, {Nat.is_lt(0n, top) == True{} : Bool},
        Ta.All(Cell<X>, cs, CellOk(~X, as, ss)), Ta.All(Raw.Raw.Slot<X>, ss, Cover(~X, ~Raw.Raw.Slot<X>, cs)), Ta.All(H.Actor<X>, as, Cover(~X, ~H.Actor<X>, cs)), Ta.All(H.Backing, Ct.Table.live(table), Free)>

# The operations that wait
# ------------------------

def Ex(-A: Data, -P: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, x => P(x)>

def All(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Fix<X>, os: List<&2, Raw.Raw>, h: Maybe<&2, Raw.Raw.Host<X>>) -> Maybe<&2, Raw.Raw.Host<X>>:
  Raw.Raw.all(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, plan.of(X, f), os, h)

def One(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Fix<X>, +h: Raw.Raw.Host<X>, o: Raw.Raw) -> Maybe<&2, Raw.Raw.Host<X>>:
  Raw.Raw.one(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, plan.of(X, f), h, o)

# the operations ops make m of the host g, which is the one at the last message
def Waits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>) -> Data:
  Ex(List<&2, Raw.Raw>, os => K.P2({K.rev(Nat, ops, Nil{}) == Op.codes(os) : List<&2, Nat>}, {All(~X, ~read, ~drive, ~restore, f, os, Some{g}) == m : Maybe<&2, Raw.Raw.Host<X>>}))

# What a request comes to
# -----------------------

def Perform(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, h: H.Host<Bi.E(~X), X>, q: H.Request) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Host.perform(~Bi.E(~X), ~X, ~M.registry(~X, ~T.Bytes()), ~(s => c => M.change(~X, ~T.Bytes(), s, c)),
    ~M.route(~X, ~T.Bytes()), ~read, ~(s => x => size => Bi.local(~X, s, x, size)), ~M.start(~X, ~T.Bytes()), ~(e => k => l => m => y => bs => drive(l)(m)(y)(bs)),
    ~(s => k => ps => pulse => Bi.publish(~X, ~read, s, k, ps, pulse)), ~Bi.ask(~X), ~(s => q => Bi.external(~X, ~restore, s, q)), h, q)

def Wrong(~X: Data, r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  match r:
    case H.Response{_, +a}: {a == H.Answer.unsupported{} : H.Answer}

def is_not_done(a: H.Answer) -> Bool:
  match a:
    case H.Answer.not_done{}: True{}
    case _: False{}

def Tabs.ops(t: Lo.Tabs) -> List<&2, Nat>:
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, ops}: ops

type Said<-K: Data, -P: @-k: K -> @-ops: List<&2, Nat> -> @-a: H.Answer -> Data> is Data:
  Said{k: K, ops: List<&2, Nat>, a: H.Answer, h: P(k)(ops)(a)}

type Four<-A: Data, -B: Data, -C: Data, -D: Data> is Data:
  Four{a: A, b: B, c: C, d: D}

type Doom<-K: Data, -P: @-t: K -> @-a: H.Answer -> Data> is Data:
  Doom{t: K, a: H.Answer, h: P(t)(a)}

type Case<-Bad: Data, -Say: Data, -Doomed: Data> is Data:
  Case.bad{h: Bad}
  Case.say{h: Say}
  Case.doom{h: Doomed}

# bad: both say that it has no meaning. say: the same answer, and the states of one core. doom: the loop has stopped, and low will
# stop at its next message, since an operation that waits has no meaning
def Same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  Case<K.P2({d == Lo.Did.bad{} : Lo.Did}, Wrong(~X, r)),
    Said<Core<X>, k => ops => a => Four<{d == Lo.Did.say{tabs.of(~X, f, k, ops), a} : Lo.Did}, {r == H.Response{loop.of(~X, f, k), a} : H.Response<H.Host<Bi.E(~X), X>>}, Ok(~X, f, k), Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{raw.of(X, k)})>>,
    Doom<Lo.Tabs, t => a => Four<{d == Lo.Did.say{t, a} : Lo.Did}, Wrong(~X, r), {is_not_done(a) == False{} : Bool}, Waits(~X, ~read, ~drive, ~restore, f, g, Tabs.ops(t), None{})>>>

# what low makes of the answers of the raw host
def Heard(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Fix<X>, m: Maybe<&2, Raw.Raw.Host<X>>, w: Lo.Wait, t: Lo.Tabs, r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  match m:
    case None{}: Wrong(~X, r)
    case Some{Raw.Raw.Host{ss, hs, top, i, qs, vs, out}}: Same(~X, ~read, ~drive, ~restore, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, Lo.Low.hears(w, Some{out}, t), r)

type Send<-H: Data, -P: @-t: Lo.Tabs -> @-ops: List<&2, Nat> -> @-w: Lo.Wait -> @-m: Maybe<&2, H> -> Data> is Data:
  Send{t: Lo.Tabs, ops: List<&2, Nat>, w: Lo.Wait, m: Maybe<&2, H>, h: P(t)(ops)(w)(m)}

type Three<-A: Data, -B: Data, -C: Data> is Data:
  Three{a: A, b: B, c: C}

def with_ops(t: Lo.Tabs, ops: List<&2, Nat>) -> Lo.Tabs:
  match t:
    case Lo.Tabs{table, held, slots, marks, top, size, links, routes, _}: Lo.Tabs{table, held, slots, marks, top, size, links, routes, ops}

# now: without a message. send: with one
type Case2<-Now: Data, -Later: Data> is Data:
  Case2.now{h: Now}
  Case2.send{h: Later}

def Does(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  Case2<Same(~X, ~read, ~drive, ~restore, f, g, d, r),
    Send<Raw.Raw.Host<X>, t => ops => w => m => Three<{d == Lo.Did.send{with_ops(t, ops), w} : Lo.Did}, Waits(~X, ~read, ~drive, ~restore, f, g, ops, m), Heard(~X, ~read, ~drive, ~restore, f, m, w, with_ops(t, Nil{}), r)>>>
